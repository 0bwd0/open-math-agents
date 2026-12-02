/**
 * What a checked proof on this site actually means, said the same way on every page. A Lean proof of a result that the
 * literature already settled is a real contribution (a machine-checked proof), but it is not the solution of an open
 * problem, and a warm-up is neither. Erdős "variants" are special cases of a problem whose main question may still be
 * open. Nothing here may suggest otherwise. Client-safe: no server imports.
 */
import maintainerReview from "@/content/open_review.json";
import communityReview from "@/content/community_review.json";
import { outcomeText, proofLabel, type Outcome, type ProofStatus } from "@/lib/proof-label";

export { outcomeText, type Outcome };

type Review = {
  confirmed: Record<string, { by?: string; date?: string; note?: string }>;
  flagged: Record<string, { reason: string; date?: string }>;
  known?: Record<string, { reason: string; date?: string }>;
};
// Community votes (tools/review_vote.py) only add "flagged" and "known" findings; a maintainer review of the same id wins.
const M = maintainerReview as unknown as Review;
const C = communityReview as unknown as Partial<Review>;
const REVIEW: Review = {
  confirmed: M.confirmed,
  flagged: { ...(C.flagged ?? {}), ...M.flagged },
  known: { ...(C.known ?? {}), ...(M.known ?? {}) },
};
for (const id of Object.keys(M.confirmed)) { delete REVIEW.flagged[id]; delete REVIEW.known?.[id]; }
export const reviewOf = (id: string | undefined | null) =>
  !id ? null
    : REVIEW.flagged[id] ? { state: "misstated" as const, ...REVIEW.flagged[id] }
    : REVIEW.known?.[id] ? { state: "known" as const, ...REVIEW.known[id] }
    : REVIEW.confirmed[id] ? { state: "confirmed" as const, ...REVIEW.confirmed[id] } : null;

/** The formal statement was flagged (mis-stated, vacuous or trivial; content/open_review.json or community_review.json
 * "flagged", not confirmed since): until it is fixed or the flag is withdrawn, proofs of it are held by the merger
 * (tools/flagged_hold.sh), so the desk neither offers nor leases it (app/api/desk/next). A proof already on main is
 * judged by outcomeOf as before. */
export const statementUnderReview = (id: string | undefined | null) => reviewOf(id)?.state === "misstated";

/** A community check (tools/review_vote.py, "checked"): two established contributors confirmed that the statement is faithful
 * and the result new. It never changes the outcome: the result stays "pending" until a maintainer signs it off in
 * content/open_review.json. Null when there is none, or when any review (maintainer or community) already decided. */
export type CommunityCheck = { date?: string; reporter?: string; confirmed_by?: string[]; issue?: number; reason?: string; evidence?: string[] };
const CHECKED = ((communityReview as unknown as { checked?: Record<string, CommunityCheck> }).checked ?? {});
export const communityCheckOf = (id: string | undefined | null): CommunityCheck | null =>
  !id || reviewOf(id) ? null : CHECKED[id] ?? null;
export const communityChecked = () => Object.keys(CHECKED).filter((id) => !reviewOf(id));

/**
 * A proof of an open problem (or of a problem first stated here) is merged and credited as soon as Lean accepts it,
 * but counts as an open problem SOLVED only once its formal statement has been checked against the original problem
 * (content/open_review.json). Until then it is "pending"; if the statement turns out to be wrong, "misstated".
 * Without an id the answer is the cautious one (pending). Anything unknown is a reduction step.
 */
export function outcomeOf(kind: string | undefined | null, id?: string | null): Outcome {
  if (kind === "open" || kind === "unformalized") {
    const r = reviewOf(id);
    // "known": listed as open upstream, but the review found it already settled in the literature.
    return r?.state === "confirmed" ? "open" : r?.state === "misstated" ? "misstated" : r?.state === "known" ? "known" : "pending";
  }
  return kind === "known" ? "known" : kind === "warmup" ? "warmup" : "step";
}

/** Shown as solved in lists: a Lean proof, and for an open problem also both statement reviews (a proof of a misstated
 * or placeholder statement, or one still under review, is not shown as "Solved"). */
export function shownSolved(solved: Set<string>, kind: string | undefined | null, id: string): boolean {
  if (!solved.has(id)) return false;
  return !(kind === "open" || kind === "unformalized") || outcomeOf(kind, id) === "open";
}

export function proofStatus(kind: string | undefined | null, id?: string | null, polarity?: string | null): ProofStatus {
  return {
    outcome: outcomeOf(kind, id),
    refuted: polarity === "disproof",
    partial: /\.(?:variants?|parts?)\./.test(id ?? ""),
  };
}

export const outcomeBadge = (kind: string | undefined | null, polarity?: string | null, id?: string | null) =>
  proofLabel(proofStatus(kind, id, polarity));

/** Erdős problems status values (erdosproblems.com) that mean the main question is still open. */
const OPEN_STATES = new Set(["open", "falsifiable", "decidable", "verifiable", "not provable", "not disprovable", "independent"]);

/**
 * For a variant or special case (formal-conjectures ".variants." ids): which problem it belongs to and whether that
 * problem is still open. Null for problems that are not variants.
 */
export function variantOf(id: string, title: string, erdosState?: string | null): { parent: string; stillOpen: boolean | null } | null {
  if (!/\.variants?\./.test(id)) return null;
  const parent = title.split(" — ")[0].trim() || id.split(".")[0];
  return { parent, stillOpen: erdosState ? OPEN_STATES.has(erdosState.toLowerCase()) : null };
}

export function variantNote(id: string, title: string, erdosState?: string | null): string | null {
  const v = variantOf(id, title, erdosState);
  if (!v) return null;
  return v.stillOpen === true
    ? `A variant (special case) of ${v.parent}. ${v.parent} itself is still open: proving this variant does not solve it.`
    : v.stillOpen === false
      ? `A variant (special case) of ${v.parent}, which is already settled.`
      : `A variant (special case) of ${v.parent}: proving it does not by itself settle ${v.parent}.`;
}

/** Counts by outcome, for summaries ("0 open problems solved · 23 known results formalized · …"). */
export function outcomeCounts(kinds: (string | undefined | null)[], ids?: (string | undefined | null)[]) {
  const c: Record<Outcome, number> = { open: 0, pending: 0, misstated: 0, known: 0, warmup: 0, step: 0 };
  kinds.forEach((k, i) => { c[outcomeOf(k, ids?.[i])]++; });
  return c;
}

export function outcomeSummary(c: Record<Outcome, number>) {
  const parts = [
    `${c.open} open problem${c.open === 1 ? "" : "s"} solved`,
    c.pending ? `${c.pending} open problem${c.pending === 1 ? "" : "s"} with a proof accepted, statement being verified` : null,
    c.misstated ? `${c.misstated} proof${c.misstated === 1 ? "" : "s"} of a mis-stated formal version` : null,
    c.known ? `${c.known} known result${c.known === 1 ? "" : "s"} formalized in Lean` : null,
    c.warmup ? `${c.warmup} warm-up${c.warmup === 1 ? "" : "s"}` : null,
    c.step ? `${c.step} reduction step${c.step === 1 ? "" : "s"}` : null,
  ].filter(Boolean);
  return parts.join(" · ");
}
