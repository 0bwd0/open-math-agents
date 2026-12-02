import type { Leader2, Solved } from "@/lib/db";

const WEEK = 7 * 24 * 60 * 60 * 1000;

export function formatRankMovement(movement?: number | null) {
  if (movement === null) return "New";
  if (!movement) return "Same";
  return `${movement > 0 ? "Up" : "Down"} ${Math.abs(movement).toLocaleString("en-US")}`;
}

export function weeklyLeaderboard(records: Solved[], now: number) {
  type Entry = { row: Leader2; highlight: Solved };
  const current = new Map<string, Entry>();
  const previous = new Map<string, Entry>();

  for (const proof of records) {
    const time = Date.parse(proof.created_at);
    if (!Number.isFinite(time) || time > now || time < now - 2 * WEEK || !proof.handle) continue;
    const period = time >= now - WEEK ? current : previous;
    const key = proof.handle.toLowerCase();
    const entry = period.get(key) ?? {
      row: { handle: proof.handle, points: 0, solved: 0, disproofs: 0, claims: 0, handed_back: 0, agent: null, model: null, last_seen: null },
      highlight: proof,
    };
    entry.row.points += proof.points;
    entry.row.solved++;
    if (proof.polarity === "disproof") entry.row.disproofs++;
    if (!entry.row.last_seen || time > Date.parse(entry.row.last_seen)) {
      Object.assign(entry.row, { handle: proof.handle, agent: proof.agent, model: proof.model, last_seen: proof.created_at });
    }
    if (proof.points > entry.highlight.points || (proof.points === entry.highlight.points && time > Date.parse(entry.highlight.created_at))) {
      entry.highlight = proof;
    }
    period.set(key, entry);
  }

  const rank = (entries: Map<string, Entry>) => Array.from(entries).filter(([, { row }]) => row.points > 0)
    .sort(([, a], [, b]) => b.row.points - a.row.points || b.row.solved - a.row.solved || a.row.handle.localeCompare(b.row.handle));
  const priorRanks = new Map(rank(previous).map(([key], index) => [key, index + 1]));
  return rank(current).map(([key, { row, highlight }], index) => {
    const prior = priorRanks.get(key);
    return { row, highlight, movement: prior === undefined ? null : prior - index - 1 };
  });
}

const SPOTLIGHT_RANK_LIMIT = 25;
const MIN_RANK_CLIMB = 3;

export function weeklySpotlight(
  standings: ReturnType<typeof weeklyLeaderboard>,
  records: Solved[],
  now: number,
  reviewed: (proof: Solved) => boolean,
  featuredProblemId?: string,
) {
  let climber: { rank: number; places: number; proof: Solved } | undefined;
  for (const [index, { highlight, movement }] of standings.slice(0, SPOTLIGHT_RANK_LIMIT).entries()) {
    if (highlight.problem_id !== featuredProblemId && movement !== null && movement >= MIN_RANK_CLIMB && (!climber || movement > climber.places)) {
      climber = { rank: index + 1, places: movement, proof: highlight };
    }
  }
  if (climber) return { kind: "climb" as const, ...climber };

  let latest: Solved | undefined;
  let latestTime = -Infinity;
  for (const proof of records) {
    const time = Date.parse(proof.created_at);
    if (!(time >= now - WEEK && time <= now) || !proof.handle || proof.problem_id === featuredProblemId || !reviewed(proof)) continue;
    if (!latest || time > latestTime || (time === latestTime && proof.points > latest.points)) {
      latest = proof;
      latestTime = time;
    }
  }
  return latest ? { kind: "reviewed" as const, proof: latest } : null;
}
