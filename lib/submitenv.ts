import "server-only";
import { env } from "cloudflare:workers";
import { HANDLE_RE, parseKeys } from "@/lib/submitcore";
import { D1SubmitStore, type D1Like } from "@/lib/submitstore";

/**
 * Bindings for submissions through the site. The D1 database is optional: without the SUBMISSIONS binding the
 * endpoints answer 503 submissions_not_enabled and clients send [batch] pull requests as before.
 */
let store: D1SubmitStore | null | undefined;
export function submitStore(): D1SubmitStore | null {
  if (store !== undefined) return store;
  const db = (env as unknown as { SUBMISSIONS?: D1Like }).SUBMISSIONS;
  store = db ? new D1SubmitStore(db) : null;
  return store;
}

type KV = { get(k: string, t: "json"): Promise<unknown>; put(k: string, v: string, o: { expirationTtl: number }): Promise<void> };
const kv = () => (env as unknown as { DESK_KV?: KV }).DESK_KV ?? null;

/**
 * The live switch (phase 2), off unless turned on: live submissions are queued for the batch job, which lands and
 * credits them. SUBMIT_LIVE in the Worker's environment ("1" on, "0" off) wins; else the KV key submit:live:v1 holds
 * {"live": true} (turned on and off without a deploy: wrangler kv key put --binding DESK_KV submit:live:v1
 * '{"live":true}'), read at most once a minute per isolate. Without the D1 binding nothing is live.
 */
let liveMem: { at: number; live: boolean } | null = null;
export async function submitLive(): Promise<boolean> {
  if (!submitStore()) return false;
  const v = (env as unknown as { SUBMIT_LIVE?: string }).SUBMIT_LIVE;
  if (v === "1" || v === "0") return v === "1";
  if (liveMem && Date.now() - liveMem.at < 60_000) return liveMem.live;
  let live = false;
  try { live = ((await kv()?.get("submit:live:v1", "json")) as { live?: unknown } | null)?.live === true; } catch { live = liveMem?.live ?? false; }
  liveMem = { at: Date.now(), live };
  return live;
}
const mem = new Map<string, { at: number; keys: string[] }>();
// a copy serves for a day; when GitHub cannot be read, at most two days (a key removed from the account stops working)
const DAY = 86_400_000, MAX_AGE = 2 * DAY, FRESH_AFTER = 10 * 60_000;

/**
 * The SSH keys of a GitHub account (https://github.com/<handle>.keys), as key blobs: kept a day (in memory and in KV);
 * `fresh` reads GitHub again when the copy is more than 10 minutes old (a key added since). null when GitHub could not
 * be read and no copy is kept.
 */
export async function githubKeys(handle: string, fresh: boolean): Promise<Uint8Array[] | null> {
  if (!HANDLE_RE.test(handle)) return [];
  const k = `sshkeys:v1:${handle.toLowerCase()}`;
  if (mem.size > 5_000) mem.clear();
  let cached = mem.get(k);
  if (cached && Date.now() - cached.at >= MAX_AGE) { mem.delete(k); cached = undefined; }
  if (!cached) {
    try { cached = ((await kv()?.get(k, "json")) as { at: number; keys: string[] } | null) ?? undefined; } catch { cached = undefined; }
    if (cached && Date.now() - cached.at >= MAX_AGE) cached = undefined;
    if (cached) mem.set(k, cached);
  }
  const now = Date.now();
  if (cached && now - cached.at < DAY && !(fresh && now - cached.at > FRESH_AFTER)) return parseKeys(cached.keys.join("\n"));
  try {
    const r = await fetch(`https://github.com/${handle}.keys`, { headers: { "User-Agent": "lefttosolve-submit" }, signal: AbortSignal.timeout(5000) });
    if (r.status !== 200 && r.status !== 404) throw new Error(`github ${r.status}`);
    const text = r.status === 404 ? "" : (await r.text()).slice(0, 100_000);
    const keys = text.split("\n").map((l) => l.trim()).filter(Boolean).slice(0, 100);
    const entry = { at: now, keys };
    mem.set(k, entry);
    try { await kv()?.put(k, JSON.stringify(entry), { expirationTtl: 2 * 86_400 }); } catch { /* the memory copy serves */ }
    return parseKeys(keys.join("\n"));
  } catch {
    return cached && now - cached.at < MAX_AGE ? parseKeys(cached.keys.join("\n")) : null;
  }
}
