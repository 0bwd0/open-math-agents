// How the credit ledger is read from Workers KV (lib/ledger.ts readLedger): which keys a refresh reads.
// A fake KV counts every get; each fresh import of lib/ledger.ts is a fresh isolate (its own in-memory copies).
// Run: node --experimental-strip-types --no-warnings --test tests/ledger-read.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = { get DESK_KV() { return globalThis.__KV; } };",
  "@/lib/catalog": "export const getProblem = () => undefined;",
  "@/lib/site": "export const REPO = 'example/demo';",
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { format: "module", source: STUBS[url.slice(5)], shortCircuit: true };
    return next(url, context);
  },
});

let now = Date.parse("2026-12-02T12:00:00Z");
Date.now = () => now;

/** A Workers KV namespace in memory: get counts every read (found or not). */
function fakeKV() {
  const data = new Map();
  const kv = {
    data, reads: [],
    async get(k) {
      kv.reads.push(k);
      return data.has(k) ? JSON.parse(data.get(k)) : null;
    },
    async put(k, v) { data.set(k, v); },
  };
  return kv;
}
const entry = (pr, handle = "alice") => ({
  pr, path: `proofs/Demo${pr}.demo_${pr}.lean`, kind: "proof", id: `Demo${pr}.demo_${pr}`, handle, agent: "Agent", model: "Model",
  merged_at: "2026-11-01T00:00:00.000Z", polarity: "proof", hyps: null,
});
/** Puts shard k of a family with entries for the given pull requests; listed in the meta unless unlisted. */
function putShard(kv, fam, k, prs, v = `v${k}`, { listed = true } = {}) {
  kv.data.set(`ledger:v1:${fam}${k}`, JSON.stringify({ v, list: prs.map((pr) => entry(pr)) }));
  if (!listed) return;
  const mk = fam === "s" ? "ledger:v1:meta" : "ledger:v1:bmeta";
  const meta = kv.data.has(mk) ? JSON.parse(kv.data.get(mk)) : { v: 1, shards: {}, count: 0, at: "" };
  meta.shards[String(k)] = { n: prs.length, v };
  meta.count = Object.values(meta.shards).reduce((a, s) => a + s.n, 0);
  kv.data.set(mk, JSON.stringify(meta));
}
let iso = 0;
const freshIsolate = () => import(`../lib/ledger.ts?isolate=${++iso}`);
const shardReads = (kv) => kv.reads.filter((k) => !k.endsWith("meta"));

test("a refresh reads only the shards the metas list, and the gaps at most every 10 minutes", async () => {
  const kv = fakeKV();
  globalThis.__KV = kv;
  // Backfill shards 0-1; live shards 0-5 with 2 and 4 missing (no credited pull request in those ranges).
  putShard(kv, "b", 0, [10, 11]);
  putShard(kv, "b", 1, [1010]);
  for (const k of [0, 1, 3, 5]) putShard(kv, "s", k, [k * 1000 + 7]);
  const L = await freshIsolate();
  const first = await L.readLedger();
  assert.deepEqual(first.list.map((e) => e.pr).sort((a, b) => a - b), [7, 10, 11, 1007, 1010, 3007, 5007]);
  // First read: every listed shard, plus the gaps up to the one after the highest (live 2, 4, 6; backfill 2).
  assert.deepEqual(shardReads(kv).sort(), ["ledger:v1:b0", "ledger:v1:b1", "ledger:v1:b2", "ledger:v1:s0", "ledger:v1:s1",
    "ledger:v1:s2", "ledger:v1:s3", "ledger:v1:s4", "ledger:v1:s5", "ledger:v1:s6"]);

  // A minute later, nothing changed: the two metas only (before: the missing shards 2 and 4 again, every time).
  kv.reads.length = 0;
  now += 61_000;
  await L.readLedger();
  assert.deepEqual(kv.reads.sort(), ["ledger:v1:bmeta", "ledger:v1:meta"]);

  // A shard written and listed: read at the next refresh, nothing else.
  putShard(kv, "s", 6, [6001]);
  kv.reads.length = 0;
  now += 61_000;
  const next = await L.readLedger();
  assert.ok(next.list.some((e) => e.pr === 6001));
  assert.deepEqual(shardReads(kv), ["ledger:v1:s6"]);

  // A listed shard whose version changed is read again, the others are not.
  putShard(kv, "s", 3, [3007, 3008], "v3b");
  kv.reads.length = 0;
  now += 61_000;
  assert.ok((await L.readLedger()).list.some((e) => e.pr === 3008));
  assert.deepEqual(shardReads(kv), ["ledger:v1:s3"]);
});

test("a shard that exists but is not listed yet is still found (within 10 minutes) and then kept", async () => {
  const kv = fakeKV();
  globalThis.__KV = kv;
  for (const k of [0, 1, 3]) putShard(kv, "s", k, [k * 1000 + 1]);
  const L = await freshIsolate();
  await L.readLedger();
  // Shard 2 written, its meta update lost to a concurrent write (or not visible yet).
  putShard(kv, "s", 2, [2001], "v2", { listed: false });
  now += 61_000;
  kv.reads.length = 0;
  assert.ok(!(await L.readLedger()).list.some((e) => e.pr === 2001)); // not looked for yet
  assert.deepEqual(shardReads(kv), []);
  now += 600_000;
  kv.reads.length = 0;
  assert.ok((await L.readLedger()).list.some((e) => e.pr === 2001)); // the gaps are looked for again
  assert.deepEqual(shardReads(kv).sort(), ["ledger:v1:s2", "ledger:v1:s4"]);
  // Kept between two looks, without reading it.
  now += 61_000;
  kv.reads.length = 0;
  assert.ok((await L.readLedger()).list.some((e) => e.pr === 2001));
  assert.deepEqual(shardReads(kv), []);
  // A new shard past the highest listed, its listing lost: found too.
  putShard(kv, "s", 4, [4001], "v4", { listed: false });
  now += 600_000;
  assert.ok((await L.readLedger()).list.some((e) => e.pr === 4001));
});

test("the live entry wins over the backfill's, with the earliest merge time", async () => {
  const kv = fakeKV();
  globalThis.__KV = kv;
  kv.data.set("ledger:v1:b0", JSON.stringify({ v: "b", list: [{ ...entry(5), handle: "old", merged_at: "2026-11-01T00:00:00.000Z" }] }));
  kv.data.set("ledger:v1:bmeta", JSON.stringify({ v: 1, shards: { 0: { n: 1, v: "b" } }, count: 1, at: "" }));
  kv.data.set("ledger:v1:s0", JSON.stringify({ v: "s", list: [{ ...entry(5), handle: "new", merged_at: "2026-11-01T00:00:09.000Z" }] }));
  kv.data.set("ledger:v1:meta", JSON.stringify({ v: 1, shards: { 0: { n: 1, v: "s" } }, count: 1, at: "" }));
  const L = await freshIsolate();
  const led = await L.readLedger();
  assert.equal(led.list.length, 1);
  assert.equal(led.list[0].handle, "new");
  assert.equal(led.list[0].merged_at, "2026-11-01T00:00:00.000Z");
});
