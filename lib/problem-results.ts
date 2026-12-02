import "server-only";
import { META, search, toCard, withExcerpts, getFullMany, prizeOf, type Problem, type Query } from "@/lib/catalog";
import { getLiveMap, getStats } from "@/lib/db";
import { cachedJSON } from "@/lib/edgecache";
import { proofStatus, shownSolved } from "@/lib/outcome";

export function problemResults(input: URLSearchParams) {
  const params = new URLSearchParams(input);
  params.sort();
  return cachedJSON(`problems-v3?${params}`, 30, () => compute(params));
}

async function compute(params: URLSearchParams) {
  const [live, stats] = await Promise.all([getLiveMap(), getStats()]);
  const proofs = new Map(stats.solved.map((row) => [row.problem_id, row.polarity]));
  const solved = new Set(proofs.keys());
  const { total, items, families } = await search({
    q: params.get("q") ?? undefined,
    kind: params.get("kind") ?? params.get("status") ?? undefined,
    source: params.get("source") ?? undefined,
    field: params.get("field") ?? undefined,
    sort: (params.get("sort") ?? undefined) as Query["sort"],
    limit: Number(params.get("limit") ?? 30),
    offset: Number(params.get("offset") ?? 0),
    live,
    solved,
    hideSolved: params.get("unsolved") === "1",
    groupFamilies: params.get("group") === "1",
  });
  const full = params.get("full") === "1";
  const details = new Map(full ? (await getFullMany(items.map((p) => p.id))).map((p) => [p.id, p]) : []);
  const cards = new Map(full ? [] : (await withExcerpts(items)).map((p) => [p.id, p]));
  const row = (p: Problem) => {
    const prize = full ? prizeOf(p) : null;
    return {
      ...(full ? { excerpt: "", ...(details.get(p.id) ?? p) } : cards.get(p.id) ?? toCard(p)),
      ...(prize && prize.usd > 0 && { eligiblePrize: prize.label }),
      liveAgents: live.get(p.id) ?? 0,
      solved: shownSolved(solved, p.kind, p.id),
      proofStatus: solved.has(p.id) ? proofStatus(p.kind, p.id, proofs.get(p.id)) : undefined,
      proofDataAvailable: stats.proofDataAvailable,
    };
  };
  return {
    total,
    upstream: { repo: META.upstream, commit: META.upstreamCommit },
    items: items.map((p) => {
      const family = families?.get(p.id);
      return { ...row(p), ...(family && { family: { title: family.title, variants: family.variants.map(row) } }) };
    }),
  };
}
