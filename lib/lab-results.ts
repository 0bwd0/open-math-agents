import { getProblem } from "@/lib/catalog";
import type { Solved } from "@/lib/db";
import { labOf, LAB_ORDER, type Lab } from "@/lib/labs";
import { proofStatus } from "@/lib/outcome";

export function isReviewedOpenProof(proof: Pick<Solved, "problem_id" | "polarity">) {
  const status = proofStatus(getProblem(proof.problem_id)?.kind, proof.problem_id, proof.polarity);
  return status.outcome === "open" && !status.partial;
}

export function isNamedLab(lab: Lab) {
  return lab !== "Other" && lab !== "Not declared";
}

export function reviewedLabResults(proofs: Solved[]) {
  const results: { proof: Solved; lab: Lab }[] = [];
  const counts = new Map<Lab, number>();
  const counted = new Set<string>();
  for (const proof of proofs) {
    if (counted.has(proof.problem_id) || !isReviewedOpenProof(proof)) continue;
    const lab = labOf(proof.agent === "reduction" ? null : proof.model);
    counted.add(proof.problem_id);
    counts.set(lab, (counts.get(lab) ?? 0) + 1);
    results.push({ proof, lab });
  }
  const ranking = LAB_ORDER.filter((lab) => isNamedLab(lab) && counts.has(lab))
    .map((lab) => ({ lab, count: counts.get(lab)! }))
    .sort((a, b) => b.count - a.count);
  return { results, ranking };
}
