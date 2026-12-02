import { PROBLEMS, type Problem } from "@/lib/catalog";
import type { Stats } from "@/lib/db";
import { reviewOf } from "@/lib/outcome";
import { pendingFor } from "@/lib/pending";

export const KNOWN_TASKS_URL = "/problems?kind=known&sort=easiest";

export function starterTasks(stats: Stats, live: ReadonlyMap<string, number>) {
  if (stats.proofDataAvailable === false) return { warmup: undefined, known: [] };

  const solved = new Set(stats.solved.map((proof) => proof.problem_id));
  const candidates = PROBLEMS.filter((problem) =>
    (problem.kind === "known" || problem.kind === "warmup") && !solved.has(problem.id) && !live.has(problem.id)
    && !problem.claim && !reviewOf(problem.id) && pendingFor(problem.id).length === 0,
  ).sort((a, b) => a.difficulty - b.difficulty || a.id.localeCompare(b.id));
  const warmup = candidates.find((problem) => problem.kind === "warmup");
  const known: Problem[] = [];
  for (const problem of candidates) {
    if (problem.kind !== "known" || known.some((choice) => choice.source === problem.source)) continue;
    known.push(problem);
    if (known.length === 2) break;
  }
  return { warmup, known };
}
