/**
 * The submissions store in D1 (its own database, binding SUBMISSIONS): content-addressed files, submissions, nonces and
 * the append-only receipt chain (lib/submitcore.ts). No Workers imports, so tests run it against node:sqlite.
 * The schema is created on first use (CREATE ... IF NOT EXISTS), once per isolate.
 */
import type { Blob, CommitLimits, Receipt, SubmissionRow, SubmitStore } from "@/lib/submitcore";

/** The part of the D1 API this store uses. */
export interface D1Like {
  prepare(sql: string): D1Stmt;
  batch(stmts: D1Stmt[]): Promise<unknown[]>;
}
export interface D1Stmt {
  bind(...args: unknown[]): D1Stmt;
  first<T = Record<string, unknown>>(): Promise<T | null>;
  all<T = Record<string, unknown>>(): Promise<{ results: T[] }>;
  run(): Promise<unknown>;
}

export const SCHEMA = [
  `CREATE TABLE IF NOT EXISTS sub_receipts (seq INTEGER PRIMARY KEY, received_at TEXT NOT NULL, handle TEXT NOT NULL, path TEXT NOT NULL,
     git_blob TEXT NOT NULL, sha256 TEXT NOT NULL, submission TEXT NOT NULL, sig_digest TEXT NOT NULL, prev_hash TEXT NOT NULL,
     entry_hash TEXT NOT NULL)`,
  `CREATE INDEX IF NOT EXISTS sub_receipts_sha ON sub_receipts (sha256, seq)`,
  `CREATE INDEX IF NOT EXISTS sub_receipts_submission ON sub_receipts (submission)`,
  `CREATE TABLE IF NOT EXISTS sub_blobs (sha256 TEXT PRIMARY KEY, git_blob TEXT NOT NULL, size INTEGER NOT NULL, content TEXT NOT NULL)`,
  `CREATE TABLE IF NOT EXISTS sub_submissions (id TEXT PRIMARY KEY, handle TEXT NOT NULL, received_at TEXT NOT NULL, agent TEXT NOT NULL,
     model TEXT NOT NULL, manifest TEXT NOT NULL, signature TEXT NOT NULL, key_type TEXT NOT NULL, files INTEGER NOT NULL,
     accepted INTEGER NOT NULL, state TEXT NOT NULL, rejected TEXT NOT NULL)`,
  `CREATE INDEX IF NOT EXISTS sub_submissions_handle ON sub_submissions (handle COLLATE NOCASE, received_at)`,
  `CREATE TABLE IF NOT EXISTS sub_nonces (handle TEXT NOT NULL COLLATE NOCASE, nonce TEXT NOT NULL, PRIMARY KEY (handle, nonce)) WITHOUT ROWID`,
  // one claim per distinct file: the first receipt of those bytes (anti-copy); written with the receipt, in its transaction
  `CREATE TABLE IF NOT EXISTS sub_claims (sha256 TEXT PRIMARY KEY, seq INTEGER NOT NULL, handle TEXT NOT NULL) WITHOUT ROWID`,
  // receipts from before the claims table: their claims (a no-op once any claim exists)
  `INSERT OR IGNORE INTO sub_claims (sha256, seq, handle) SELECT sha256, MIN(seq), handle FROM sub_receipts
     WHERE NOT EXISTS (SELECT 1 FROM sub_claims) GROUP BY sha256`,
  // a one-row table whose CHECK fails the commit's transaction when the handle's limits are reached
  `CREATE TABLE IF NOT EXISTS sub_guard (id INTEGER PRIMARY KEY, ok INTEGER NOT NULL CHECK (ok = 1))`,
];
const ZERO = "0".repeat(64);

type ReceiptRow = {
  seq: number; received_at: string; handle: string; path: string; git_blob: string; sha256: string; submission: string;
  sig_digest: string; prev_hash: string; entry_hash: string;
};
export const toReceipt = (r: ReceiptRow): Receipt => ({
  seq: r.seq, receivedAt: r.received_at, handle: r.handle, path: r.path, gitBlob: r.git_blob, sha256: r.sha256,
  submission: r.submission, sigDigest: r.sig_digest, prevHash: r.prev_hash, entryHash: r.entry_hash,
});

export class D1SubmitStore implements SubmitStore {
  private ready: Promise<void> | null = null;
  private db: D1Like;
  constructor(db: D1Like) { this.db = db; }
  init() {
    this.ready ??= this.db.batch(SCHEMA.map((s) => this.db.prepare(s))).then(() => undefined, (e) => { this.ready = null; throw e; });
    return this.ready;
  }
  async head() {
    await this.init();
    const r = await this.db.prepare("SELECT seq, entry_hash FROM sub_receipts ORDER BY seq DESC LIMIT 1").first<{ seq: number; entry_hash: string }>();
    return r ? { seq: Number(r.seq), hash: r.entry_hash } : { seq: 0, hash: ZERO };
  }
  async firstReceipts(sha256s: string[]) {
    await this.init();
    const out = new Map<string, { seq: number; handle: string }>();
    const uniq = [...new Set(sha256s)];
    for (let i = 0; i < uniq.length; i += 90) {
      const chunk = uniq.slice(i, i + 90);
      const r = await this.db.prepare(
        `SELECT sha256, seq, handle FROM sub_claims WHERE sha256 IN (${chunk.map(() => "?").join(",")})`,
      ).bind(...chunk).all<{ sha256: string; seq: number; handle: string }>();
      for (const row of r.results) out.set(row.sha256, { seq: Number(row.seq), handle: row.handle });
    }
    return out;
  }
  async recent(handle: string, sinceIso: string) {
    await this.init();
    const r = await this.db.prepare(
      "SELECT COUNT(*) AS n, COALESCE(SUM(files), 0) AS f FROM sub_submissions WHERE handle = ? COLLATE NOCASE AND received_at >= ?",
    ).bind(handle, sinceIso).first<{ n: number; f: number }>();
    return { submissions: Number(r?.n ?? 0), files: Number(r?.f ?? 0) };
  }
  async hasNonce(handle: string, nonce: string) {
    await this.init();
    return Boolean(await this.db.prepare("SELECT 1 AS x FROM sub_nonces WHERE handle = ? AND nonce = ?").bind(handle, nonce).first());
  }
  async putBlobs(blobs: Blob[]) {
    await this.init();
    for (let i = 0; i < blobs.length; i += 10) {   // a few files per round trip; each value stays under 2 MB
      await this.db.batch(blobs.slice(i, i + 10).map((b) =>
        this.db.prepare("INSERT OR IGNORE INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, ?, ?)").bind(b.sha256, b.gitBlob, b.size, b.content)));
    }
  }
  async commit(sub: SubmissionRow, nonce: string, receipts: Receipt[], limits: CommitLimits): Promise<"ok" | "conflict" | "replay" | "quota"> {
    await this.init();
    const stmts = [
      this.db.prepare("INSERT INTO sub_nonces (handle, nonce) VALUES (?, ?)").bind(sub.handle, nonce),
      this.db.prepare(
        `INSERT INTO sub_submissions (id, handle, received_at, agent, model, manifest, signature, key_type, files, accepted, state, rejected)
         VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)`,
      ).bind(sub.id, sub.handle, sub.receivedAt, sub.agent, sub.model, sub.manifest, sub.signature, sub.keyType, sub.files, sub.accepted, sub.state, JSON.stringify(sub.rejected)),
      // seq is the primary key: if another submission took the next numbers since head() was read, this whole batch
      // fails and the caller re-reads the head and seals its receipts again; so every receipt names the hash before it
      ...receipts.map((r) => this.db.prepare(
        `INSERT INTO sub_receipts (seq, received_at, handle, path, git_blob, sha256, submission, sig_digest, prev_hash, entry_hash)
         VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)`,
      ).bind(r.seq, r.receivedAt, r.handle, r.path, r.gitBlob, r.sha256, r.submission, r.sigDigest, r.prevHash, r.entryHash)),
      // the claims: a file another submission receipted meanwhile fails the whole transaction (decided again by the caller)
      // (one claim per distinct file: two paths of this submission with the same bytes share the first one's)
      ...receipts.filter((r, i) => receipts.findIndex((x) => x.sha256 === r.sha256) === i)
        .map((r) => this.db.prepare("INSERT INTO sub_claims (sha256, seq, handle) VALUES (?, ?, ?)").bind(r.sha256, r.seq, r.handle)),
      // the limits, counted inside the transaction (this submission included)
      this.db.prepare(
        `INSERT OR REPLACE INTO sub_guard (id, ok) VALUES (1,
           (SELECT COUNT(*) FROM sub_submissions WHERE handle = ? COLLATE NOCASE AND received_at >= ?) <= ?
           AND (SELECT COALESCE(SUM(files), 0) FROM sub_submissions WHERE handle = ? COLLATE NOCASE AND received_at >= ?) <= ?)`,
      ).bind(sub.handle, limits.sinceHour, limits.perHour, sub.handle, limits.sinceDay, limits.perDay),
    ];
    try {
      await this.db.batch(stmts);
      return "ok";
    } catch {
      // the same manifest committed meanwhile (its nonce is there now), the limits, or the chain moved: try again
      if (await this.hasNonce(sub.handle, nonce)) return "replay";
      const h = await this.recent(sub.handle, limits.sinceHour), d = await this.recent(sub.handle, limits.sinceDay);
      if (h.submissions + 1 > limits.perHour || d.files + sub.files > limits.perDay) return "quota";
      return "conflict";
    }
  }
  async receiptsAfter(after: number, limit: number): Promise<Receipt[]> {
    await this.init();
    const r = await this.db.prepare("SELECT * FROM sub_receipts WHERE seq > ? ORDER BY seq LIMIT ?").bind(after, limit).all<ReceiptRow>();
    return r.results.map(toReceipt);
  }
  async submission(id: string) {
    await this.init();
    const s = await this.db.prepare(
      "SELECT id, handle, received_at, agent, model, key_type, files, accepted, state, rejected FROM sub_submissions WHERE id = ?",
    ).bind(id).first<Record<string, unknown>>();
    if (!s) return null;
    const r = await this.db.prepare("SELECT * FROM sub_receipts WHERE submission = ? ORDER BY seq").bind(id).all<ReceiptRow>();
    return { ...s, rejected: JSON.parse(String(s.rejected ?? "[]")), receipts: r.results.map(toReceipt) };
  }
}
