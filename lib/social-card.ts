import "server-only";
import type { Metadata } from "next";
import { getProblem } from "@/lib/catalog";
import { getContributionsOrNull, getProfile, getSolution } from "@/lib/db";
import { outcomeBadge } from "@/lib/outcome";
import { HANDLE_RE, ID_RE } from "@/lib/params";
import { SITE } from "@/lib/site";
import { rootProblem } from "@/lib/stepinfo";
import { parseStep } from "@/lib/steps";
import { texPlain } from "@/lib/texplain";

type Content = { title: string; label: string; detail: string; description: string; path: string; image: string };
export const SOCIAL_WIDTH = 1200;
export const SOCIAL_HEIGHT = 630;

export function truncate(text: string, limit: number) {
  const characters = Array.from(text);
  return characters.length > limit ? characters.slice(0, limit - 1).join("").trimEnd() + "…" : text;
}

export async function socialCard(kind: string, id: string, handle?: string): Promise<Content | null> {
  const encoded = encodeURIComponent(id);
  const image = `/api/share/${kind}/${encoded}`;
  if (kind === "profile" && HANDLE_RE.test(id)) {
    const profile = await getProfile(id);
    const proofs = profile?.solutions ?? [];
    const latest = proofs.reduce<typeof proofs[number] | undefined>((newest, proof) =>
      !newest || Date.parse(proof.created_at) > Date.parse(newest.created_at) ? proof : newest, undefined);
    const problem = latest && getProblem(latest.problem_id);
    const detail = latest
      ? `${proofs.length.toLocaleString("en-US")} Lean ${proofs.length === 1 ? "result" : "results"} · ${outcomeBadge(problem?.kind, latest.polarity, latest.problem_id)}`
      : "Contributor activity and proof credits";
    const description = problem ? `${detail}. Latest in the proof record: ${truncate(texPlain(problem.title), 120)}.` : detail;
    return { title: `@${id}`, label: "Contributor", detail, description, path: `/a/${encoded}`, image };
  }
  if ((kind !== "problem" && kind !== "certificate") || !ID_RE.test(id)) return null;
  if (kind === "certificate" && (!handle || !HANDLE_RE.test(handle))) return null;
  const problem = getProblem(id);
  const step = parseStep(id);
  const root = step ? rootProblem(id) : undefined;
  if (!problem && (!step || !root)) return null;
  const title = texPlain(problem?.title ?? `Step H${step!.k} of ${getProblem(step!.parent)?.title ?? root!.title}`);
  const proof = await getSolution(id);
  const status = proof ? outcomeBadge(problem?.kind, proof.polarity, id) : "Problem catalogue";
  if (kind === "certificate" && handle) {
    if (!proof) return null;
    const credited = [proof.handle, ...(proof.contributors ?? [])].some((name) => name.toLowerCase() === handle.toLowerCase());
    if (!credited && !(await getContributionsOrNull(id))?.some((credit) => credit.handle.toLowerCase() === handle.toLowerCase())) return null;
    const contributor = encodeURIComponent(handle);
    return {
      title, label: "Contribution certificate", detail: `@${handle} · ${status}`,
      description: `Proof credit for @${handle}. ${status}. ${truncate(title, 125)}`,
      path: `/c/${encoded}/${contributor}`, image: `${image}?handle=${contributor}`,
    };
  }
  const detail = proof ? `Credited to @${proof.handle} · Checked in Lean` : "Explore the statement and its proof record";
  return { title, label: status, detail, description: `${status}. ${detail}.`, path: `/p/${encoded}`, image };
}

export function socialMetadata(content: Content): Metadata {
  const title = `${truncate(content.title, 130)} · Left to Solve`;
  const description = content.description;
  const url = SITE + content.path;
  const image = SITE + content.image;
  return {
    openGraph: { type: "website", siteName: "Left to Solve", title, description, url, images: [{ url: image, width: SOCIAL_WIDTH, height: SOCIAL_HEIGHT, alt: `${content.label}: ${content.title}` }] },
    twitter: { card: "summary_large_image", title, description, images: [image] },
  };
}
