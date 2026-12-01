// Submissions through the site (lib/submitcore.ts, lib/submitstore.ts): manifests, SSH signatures made by ssh-keygen
// (Ed25519, ECDSA, RSA), the door's checks and the receipt chain, against an in-memory store and, when node:sqlite is
// available, the D1 store's SQL. Run: node --experimental-strip-types --no-warnings --test tests/submit.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, writeFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import {
  CONSENT_V1, MANIFEST_HEADER, NAMESPACE, LIMITS, acceptSubmission, gitBlobId, parseKeys, parseManifest, parseSshSig,
  receiptLine, sha256hex, verifyChain, verifySshSig,
} from "../lib/submitcore.ts";
import { D1SubmitStore } from "../lib/submitstore.ts";

const dir = mkdtempSync(join(tmpdir(), "oma-submit-"));
test.after(() => rmSync(dir, { recursive: true, force: true }));
const enc = new TextEncoder();
function keygen(name, args) {
  execFileSync("ssh-keygen", ["-q", "-N", "", "-C", name, "-f", join(dir, name), ...args]);
  return { key: join(dir, name), pub: readFileSync(join(dir, name + ".pub"), "utf8") };
}
const ED = keygen("ed", ["-t", "ed25519"]);
const EC = keygen("ec", ["-t", "ecdsa", "-b", "256"]);
const RSA = keygen("rsa", ["-t", "rsa", "-b", "3072"]);
const OTHER = keygen("other", ["-t", "ed25519"]);
let n = 0;
function sign(key, text, ns = NAMESPACE) {
  const f = join(dir, `m${n++}.txt`);
  writeFileSync(f, text);
  execFileSync("ssh-keygen", ["-Y", "sign", "-q", "-f", key, "-n", ns, f]);
  return readFileSync(f + ".sig", "utf8");
}
async function manifest(handle, files, { time = new Date().toISOString().replace(/\.\d+Z$/, "Z"), nonce, consent = CONSENT_V1 } = {}) {
  const lines = [MANIFEST_HEADER, `handle ${handle}`, "agent test-agent", "model test-model", `time ${time}`,
    `nonce ${nonce ?? (await sha256hex(String(Math.random()))).slice(0, 32)}`, `consent ${consent}`];
  for (const p of Object.keys(files).sort()) {
    const b = enc.encode(files[p]);
    lines.push(`file ${p} ${await gitBlobId(b)} ${await sha256hex(b)}`);
  }
  return lines.join("\n") + "\n";
}
async function body(handle, files, key = ED.key, opts = {}) {
  const m = opts.manifest ?? await manifest(handle, files, opts);
  return { manifest: m, signature: sign(key, m, opts.ns), files };
}

class MemStore {
  receipts = []; blobs = new Map(); subs = []; nonces = new Set(); conflicts = 0;
  async head() { const r = this.receipts.at(-1); return r ? { seq: r.seq, hash: r.entryHash } : { seq: 0, hash: "0".repeat(64) }; }
  async firstReceipts(shas) {
    const m = new Map();
    for (const r of this.receipts) if (shas.includes(r.sha256) && !m.has(r.sha256)) m.set(r.sha256, { seq: r.seq, handle: r.handle });
    return m;
  }
  async recent(handle, since) {
    const s = this.subs.filter((x) => x.handle.toLowerCase() === handle.toLowerCase() && x.receivedAt >= since);
    return { submissions: s.length, files: s.reduce((a, x) => a + x.files, 0) };
  }
  async hasNonce(h, nonce) { return this.nonces.has(`${h.toLowerCase()} ${nonce}`); }
  async putBlobs(bs) { for (const b of bs) this.blobs.set(b.sha256, b); }
  async commit(sub, nonce, rs, limits) {
    if (this.conflicts > 0) { this.conflicts--; return "conflict"; }
    if (await this.hasNonce(sub.handle, nonce)) return "replay";
    const h = await this.head();
    if (rs.length && (rs[0].seq !== h.seq + 1 || rs[0].prevHash !== h.hash)) return "conflict";
    if (rs.some((r) => this.receipts.some((x) => x.sha256 === r.sha256))) return "conflict";   // claims (per distinct file)
    const hour = await this.recent(sub.handle, limits.sinceHour), day = await this.recent(sub.handle, limits.sinceDay);
    if (hour.submissions + 1 > limits.perHour || day.files + sub.files > limits.perDay) return "quota";
    this.nonces.add(`${sub.handle.toLowerCase()} ${nonce}`); this.subs.push(sub); this.receipts.push(...rs);
    return "ok";
  }
}
const keysOf = { alice: [ED, EC, RSA].map((k) => k.pub).join("\n"), bob: OTHER.pub };
const lookup = async (handle) => parseKeys(keysOf[handle.toLowerCase()] ?? "");

test("git blob ids match git hash-object", async () => {
  const f = join(dir, "blob.lean");
  writeFileSync(f, "theorem t : True := trivial\n");
  const want = execFileSync("git", ["hash-object", f], { encoding: "utf8" }).trim();
  assert.equal(await gitBlobId(new Uint8Array(readFileSync(f))), want);
});

test("signatures by Ed25519, ECDSA and RSA keys verify; another namespace, another message or a forged key do not", async () => {
  const m = await manifest("alice", { "proofs/a.lean": "x" });
  for (const k of [ED, EC, RSA]) {
    const sig = parseSshSig(sign(k.key, m));
    assert.equal(await verifySshSig(sig, enc.encode(m)), true, k.key);
    assert.equal(await verifySshSig(sig, enc.encode(m + "tampered")), false);
  }
  const other = parseSshSig(sign(ED.key, m, "file"));
  assert.equal(await verifySshSig(other, enc.encode(m)), false);
  const forged = { ...parseSshSig(sign(ED.key, m)), publicKey: parseKeys(OTHER.pub)[0] };
  assert.equal(await verifySshSig(forged, enc.encode(m)), false);
});

test("manifests: exact format, consent, sorted paths, submission paths only", async () => {
  const ok = await manifest("alice", { "proofs/a.lean": "x", "statements/a.lean": "y" });
  assert.equal(parseManifest(ok).files.length, 2);
  assert.throws(() => parseManifest(ok.replace(CONSENT_V1, "I agree")), /consent_required/);
  const lines = ok.trimEnd().split("\n");
  assert.throws(() => parseManifest([...lines.slice(0, 7), lines[8], lines[7]].join("\n") + "\n"), /bad_manifest/);
  assert.throws(() => parseManifest(ok.replace("proofs/a.lean", "tools/a.lean")), /bad_path/);
  assert.throws(() => parseManifest(ok.trimEnd()), /bad_manifest/);
  assert.throws(() => parseManifest(ok.replace("handle alice", "handle -x")), /bad_handle/);
});

test("the door: receipts for new files, chained; resends, copies and bad requests refused", async () => {
  const s = new MemStore();
  const files = { "proofs/a.lean": "theorem a : True := trivial\n", "statements/a.lean": "theorem sa : Prop := True\n" };
  const r1 = await acceptSubmission(s, lookup, await body("alice", files));
  assert.equal(r1.ok, true, JSON.stringify(r1));
  assert.deepEqual(r1.receipts.map((r) => [r.seq, r.path]), [[1, "proofs/a.lean"], [2, "statements/a.lean"]]);
  assert.equal(r1.mode, "shadow");
  assert.equal(await verifyChain(s.receipts), true);
  assert.equal(s.blobs.size, 2);
  // the same files again from alice: already received; from bob: an identical earlier receipt (no new receipt)
  const again = await acceptSubmission(s, lookup, await body("alice", files));
  assert.deepEqual(again.rejected.map((r) => [r.path, r.reason, r.receipt]), [["proofs/a.lean", "already_received", 1], ["statements/a.lean", "already_received", 2]]);
  const copy = await acceptSubmission(s, lookup, await body("bob", { "proofs/a.lean": files["proofs/a.lean"] }, OTHER.key));
  assert.deepEqual(copy.rejected, [{ path: "proofs/a.lean", reason: "identical_to_an_earlier_receipt", receipt: 1 }]);
  assert.equal(s.receipts.length, 2);
  // a file that is not what the manifest says, a key not on the account, a replayed manifest, a stale clock
  const b = await body("alice", { "proofs/b.lean": "b" });
  assert.equal((await acceptSubmission(s, lookup, { ...b, files: { "proofs/b.lean": "c" } })).error, "file_mismatch");
  assert.equal((await acceptSubmission(s, lookup, await body("alice", { "proofs/c.lean": "c" }, OTHER.key))).error, "key_not_on_github");
  assert.equal((await acceptSubmission(s, lookup, b)).ok, true);
  assert.equal((await acceptSubmission(s, lookup, b)).error, "replay");
  const old = await body("alice", { "proofs/d.lean": "d" }, ED.key, { time: "2020-01-01T00:00:00Z" });
  assert.equal((await acceptSubmission(s, lookup, old)).error, "bad_time");
  assert.equal((await acceptSubmission(s, lookup, await body("alice", { "proofs/e.lean": "e" }, ED.key, { ns: "file" }))).error, "bad_signature");
  assert.equal((await acceptSubmission(s, lookup, { manifest: 1 })).error, "bad_request");
  assert.equal(await verifyChain(s.receipts), true);
});

test("the door: the chain moved meanwhile, so the receipts are sealed again; GitHub unreadable is a retryable 503", async () => {
  const s = new MemStore();
  s.conflicts = 2;
  const r = await acceptSubmission(s, lookup, await body("alice", { "proofs/x.lean": "x" }));
  assert.equal(r.ok, true);
  assert.equal(await verifyChain(s.receipts), true);
  const down = await acceptSubmission(s, async () => null, await body("alice", { "proofs/y.lean": "y" }));
  assert.deepEqual([down.status, down.error], [503, "keys_unavailable"]);
});

test("the door: rate limits per hour and per day", async () => {
  const s = new MemStore();
  const now = new Date();
  for (let i = 0; i < LIMITS.submissionsPerHour; i++) s.subs.push({ handle: "alice", receivedAt: now.toISOString(), files: 1 });
  const r = await acceptSubmission(s, lookup, await body("alice", { "proofs/z.lean": "z" }));
  assert.deepEqual([r.status, r.error], [429, "rate_limited"]);
});

test("a long malformed signature is refused at once", async () => {
  const t0 = Date.now();
  assert.throws(() => parseSshSig("-----BEGIN SSH SIGNATURE-----".repeat(20_000)), /bad_signature/);
  assert.throws(() => parseSshSig("-----BEGIN SSH SIGNATURE-----\nAAAA\n-----END SSH SIGNATURE-----\n-----BEGIN SSH SIGNATURE-----\nAAAA\n-----END SSH SIGNATURE-----"), /bad_signature/);
  assert.ok(Date.now() - t0 < 200);
});

test("receipt lines are canonical and the chain detects any edit", async () => {
  const s = new MemStore();
  await acceptSubmission(s, lookup, await body("alice", { "proofs/p.lean": "p", "proofs/q.lean": "q" }));
  const rs = s.receipts.map((r) => ({ ...r }));
  assert.match(receiptLine(rs[0]), /^r1 1 \S+ alice proofs\/p\.lean [0-9a-f]{40} [0-9a-f]{64} [0-9a-f]{24} [0-9a-f]{64} 0{64}$/);
  rs[0].handle = "mallory";
  assert.equal(await verifyChain(rs), false);
});

// The D1 store's SQL, on SQLite (node:sqlite where this Node has it).
let sqlite = null;
try { sqlite = await import("node:sqlite"); } catch { /* older Node: skipped */ }
function d1(db) {
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => db.prepare(sql).run(...args),
    _run: () => db.prepare(sql).run(...args),
  });
  return {
    prepare: (sql) => mk(sql, []),
    async batch(stmts) {
      db.exec("BEGIN");
      try { const out = stmts.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; }
    },
  };
}
test("the D1 store: receipts, duplicates, replays, a moved chain and the submission view", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const r1 = await acceptSubmission(s, lookup, await body("alice", { "proofs/a.lean": "a", "statements/a.lean": "sa" }));
  assert.equal(r1.ok, true, JSON.stringify(r1));
  const b = await body("Alice", { "proofs/b.lean": "b", "proofs/a.lean": "a" });
  const r2 = await acceptSubmission(s, lookup, b);
  assert.deepEqual(r2.rejected, [{ path: "proofs/a.lean", reason: "already_received", receipt: 1 }]);
  assert.equal((await acceptSubmission(s, lookup, b)).error, "replay");
  // another writer took the next number: commit reports a conflict and nothing of the batch stands
  const h = await s.head();
  db.prepare("INSERT INTO sub_receipts VALUES (?, 'x', 'z', 'proofs/z.lean', ?, ?, 'zz', 'd', ?, ?)").run(h.seq + 1, "0".repeat(40), "1".repeat(64), h.hash, "2".repeat(64));
  const sub = { id: "f".repeat(24), handle: "alice", receivedAt: new Date().toISOString(), agent: "", model: "", manifest: "", signature: "", keyType: "ssh-ed25519", files: 1, accepted: 1, state: "shadow", rejected: [] };
  assert.equal(await s.commit(sub, "9".repeat(32), [{ seq: h.seq + 1, receivedAt: sub.receivedAt, handle: "alice", path: "proofs/w.lean", gitBlob: "0".repeat(40), sha256: "3".repeat(64), submission: sub.id, sigDigest: "d", prevHash: h.hash, entryHash: "4".repeat(64) }], { sinceHour: "2000-01-01T00:00:00Z", sinceDay: "2000-01-01T00:00:00Z", perHour: 60, perDay: 5000 }), "conflict");
  assert.equal(await s.hasNonce("alice", "9".repeat(32)), false);
  db.prepare("DELETE FROM sub_receipts WHERE seq = ?").run(h.seq + 1);
  // two handles send the same new bytes at once: one receipt, the other is told it is identical to it
  const same = "theorem raced : True := trivial\n";
  const [ra, rb] = await Promise.all([
    acceptSubmission(s, lookup, await body("alice", { "proofs/raced.lean": same })),
    acceptSubmission(s, lookup, await body("bob", { "proofs/raced.lean": same }, OTHER.key)),
  ]);
  assert.equal(ra.receipts.length + rb.receipts.length, 1, JSON.stringify([ra, rb]));
  assert.deepEqual([...ra.rejected, ...rb.rejected].map((r) => r.reason), ["identical_to_an_earlier_receipt"]);
  // two paths of one submission with the same bytes: both receipted, one claim
  const twin = await acceptSubmission(s, lookup, await body("alice", { "proofs/t1.lean": "twin\n", "proofs/t2.lean": "twin\n" }));
  assert.equal(twin.ok, true, JSON.stringify(twin));
  assert.equal(twin.receipts.length, 2);
  const all = await s.receiptsAfter(0, 100);
  assert.equal(all.length, 6);
  assert.equal(await verifyChain(all), true);
  const view = await s.submission(r1.submission);
  assert.deepEqual(view.receipts.map((r) => r.path), ["proofs/a.lean", "statements/a.lean"]);
  assert.equal((await s.recent("ALICE", "2000-01-01T00:00:00Z")).submissions, 4);
  // receipts from before the claims table get their claims when the store starts
  db.exec("DELETE FROM sub_claims");
  const s2 = new D1SubmitStore(d1(db));
  const copy = await acceptSubmission(s2, lookup, await body("bob", { "proofs/a.lean": "a" }, OTHER.key));
  assert.deepEqual(copy.rejected.map((r) => r.reason), ["identical_to_an_earlier_receipt"]);
});

test("the D1 store: the hourly limit holds for submissions sent at once", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  await s.init();
  const at = new Date().toISOString();
  for (let i = 0; i < LIMITS.submissionsPerHour - 1; i++) {
    db.prepare("INSERT INTO sub_submissions VALUES (?, 'alice', ?, '', '', '', '', 'ssh-ed25519', 1, 1, 'shadow', '[]')").run(`seed${i}`, at);
  }
  const out = await Promise.all([
    acceptSubmission(s, lookup, await body("alice", { "proofs/q1.lean": "q1" })),
    acceptSubmission(s, lookup, await body("alice", { "proofs/q2.lean": "q2" })),
  ]);
  assert.deepEqual(out.map((r) => r.status).sort(), [200, 429], JSON.stringify(out));
  assert.equal((await s.recent("alice", "2000-01-01T00:00:00Z")).submissions, LIMITS.submissionsPerHour);
});
