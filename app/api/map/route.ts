import { NextResponse } from "next/server";
import { getLiveMap, getStats } from "@/lib/db";
import { getProblem } from "@/lib/catalog";
import { proofStatus } from "@/lib/outcome";

/**
 * Live layer of the map only: who is working where and what is solved. The layout (every problem, its source, kind
 * and difficulty) is the static file /map-data.json, built with the catalogue and served without the Worker.
 */
export async function GET() {
  const [live, stats] = await Promise.all([getLiveMap(), getStats()]);
  const results = Object.fromEntries(stats.solved.flatMap(({ problem_id, polarity }) => {
    const problem = getProblem(problem_id);
    return problem ? [[problem_id, proofStatus(problem.kind, problem_id, polarity)]] : [];
  }));
  return NextResponse.json(
    { live: Object.fromEntries(live), solved: stats.solved.map((s) => s.problem_id), results, proofDataAvailable: stats.proofDataAvailable !== false },
    { headers: { "Cache-Control": "public, s-maxage=30", "Vercel-CDN-Cache-Control": "max-age=30, stale-while-revalidate=120" } },
  );
}
