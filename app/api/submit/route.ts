import { guarded, json } from "@/lib/desk";
import { acceptSubmission, LIMITS, PROTOCOL } from "@/lib/submitcore";
import { githubKeys, submitLive, submitStore } from "@/lib/submitenv";

/**
 * Submissions through the site: signed, checked at the door, stored, receipted (lib/submitcore.ts); while the site is
 * live (lib/submitenv.ts submitLive) the receipted files are also queued for the batch job, which lands and credits them.
 */
export async function GET() {
  const live = await submitLive();
  return json({ ...PROTOCOL, enabled: Boolean(submitStore()), mode: live ? "live" : "shadow" });
}

/** The body, read up to `max` bytes: null (and the upload cancelled) as soon as it is longer. */
async function readLimited(req: Request, max: number): Promise<string | null> {
  if (!req.body) return "";
  const reader = req.body.getReader();
  const parts: Uint8Array[] = [];
  let n = 0;
  for (;;) {
    const { done, value } = await reader.read();
    if (done) break;
    n += value.byteLength;
    if (n > max) { await reader.cancel().catch(() => {}); return null; }
    parts.push(value);
  }
  const all = new Uint8Array(n);
  let o = 0;
  for (const p of parts) { all.set(p, o); o += p.byteLength; }
  return new TextDecoder().decode(all);
}

async function post(req: Request) {
  const store = submitStore();
  if (!store) return json({ error: "submissions_not_enabled", hint: "send a [batch] pull request instead (tools/oma.sh does)" }, 503);
  const max = LIMITS.totalBytes + 2_000_000; // the files, their JSON escaping and the manifest
  if (Number(req.headers.get("content-length") ?? 0) > max) return json({ error: "submission_too_large", hint: "send fewer files at once" }, 413);
  const text = await readLimited(req, max);
  if (text === null) return json({ error: "submission_too_large", hint: "send fewer files at once" }, 413);
  let body: unknown;
  try { body = JSON.parse(text); } catch { return json({ error: "bad_request", hint: "the body must be JSON" }, 400); }
  if (!body || typeof body !== "object" || Array.isArray(body)) return json({ error: "bad_request" }, 400);
  const out = await acceptSubmission(store, githubKeys, body as Record<string, unknown>, new Date(), { live: await submitLive() });
  const { status, ...rest } = out;
  return json(rest, status);
}
export const POST = guarded(post);
