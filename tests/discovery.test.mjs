import assert from "node:assert/strict";
import { test } from "node:test";
import { CATALOGUE_DEFAULTS, DEFAULT_PROBLEM_FILTERS, catalogueResultsParams, problemFilterParams, readCatalogueFilters, readProblemFilters } from "../lib/problem-filters.ts";
import { groupProblemFamilies } from "../lib/problem-families.ts";
import { proofLabel } from "../lib/proof-label.ts";
import { weeklyLeaderboard, weeklySpotlight } from "../lib/weekly-leaderboard.ts";

const now = Date.parse("2026-12-02T00:00:00Z");
const day = 86_400_000;
const record = (id, handle, daysAgo, points) => ({
  problem_id: id, handle, created_at: new Date(now - daysAgo * day).toISOString(),
  points, polarity: "proof", agent: null, model: null, pr_url: "", contributors: null,
});

test("weekly ranks use adjacent seven-day windows and link the highest-scoring proof", () => {
  const rows = weeklyLeaderboard([
    record("previous-winner", "bob", 8, 50),
    record("previous-runner-up", "Alice", 14, 25),
    record("outside", "Old", 15, 100),
    record("future", "Future", -1, 100),
    record("held", "Held", 0, 0),
    record("newest", "alice", 0, 10),
    record("top-proof", "ALICE", 7, 22),
    record("bob-now", "bob", 6, 19),
    record("new", "Charlie", 5, 14),
  ], now);
  assert.deepEqual(rows.map(({ row, movement, highlight }) => [row.handle, row.points, movement, highlight.problem_id]), [
    ["alice", 32, 1, "top-proof"], ["bob", 19, -1, "bob-now"], ["Charlie", 14, null, "new"],
  ]);
});

test("the weekly spotlight uses a qualifying climb or a reviewed result from the same rolling window", () => {
  const climb = record("climb", "alice", 2, 50);
  const reviewed = record("reviewed", "bob", 1, 25);
  const records = [climb, reviewed, record("pending", "carol", 0, 100),
    record("older-reviewed", "dan", 8, 900), record("future-reviewed", "dan", -1, 900)];
  const isReviewed = (proof) => proof.problem_id.includes("reviewed");
  assert.deepEqual(weeklySpotlight([{ highlight: climb, movement: 4 }], records, now, isReviewed),
    { kind: "climb", rank: 1, places: 4, proof: climb });
  assert.deepEqual(weeklySpotlight([{ highlight: climb, movement: 4 }], records, now, isReviewed, climb.problem_id),
    { kind: "reviewed", proof: reviewed });
  assert.equal(weeklySpotlight([], records, now, isReviewed, reviewed.problem_id), null);
  assert.deepEqual(weeklySpotlight([{ highlight: climb, movement: null }, { highlight: reviewed, movement: 2 }], records, now, isReviewed),
    { kind: "reviewed", proof: reviewed });
  assert.equal(weeklySpotlight([], records, now, () => false), null);
});

test("catalogue URLs round-trip search and filters and ignore unknown filters", () => {
  const filters = { q: "Erdős & prime", kind: "known", source: "Erdős Problems", field: "Number Theory", sort: "easiest" };
  assert.deepEqual(readProblemFilters(problemFilterParams(filters), ["Erdős Problems"], ["Number Theory"]), filters);
  assert.deepEqual(readProblemFilters(new URLSearchParams("kind=nope&source=nope&field=nope&sort=nope"), [], []), DEFAULT_PROBLEM_FILTERS);
});

test("reviewed special cases and other Lean results have distinct public labels", () => {
  assert.equal(proofLabel({ outcome: "open", refuted: true, partial: false }), "Open problem refuted");
  assert.equal(proofLabel({ outcome: "open", refuted: false, partial: true }), "Special case proved");
  assert.match(proofLabel({ outcome: "pending", refuted: false, partial: false }), /statement being verified/);
  assert.match(proofLabel({ outcome: "known", refuted: false, partial: false }), /Known result/);
});


test("problem browsing defaults to unsolved open tasks while text searches span all kinds", () => {
  const browse = catalogueResultsParams(CATALOGUE_DEFAULTS);
  assert.equal(browse.get("kind"), "open");
  assert.equal(browse.get("sort"), "easiest");
  assert.equal(browse.get("unsolved"), "1");
  assert.equal(browse.get("group"), "1");

  const search = readCatalogueFilters(new URLSearchParams("q=Collatz"), [], []);
  assert.equal(catalogueResultsParams(search).get("kind"), "all");
  assert.equal(catalogueResultsParams(search).has("group"), false);
  assert.equal(catalogueResultsParams(search).has("unsolved"), false);
  assert.equal(catalogueResultsParams({ ...search, kind: "known" }).get("kind"), "known");
  assert.equal(catalogueResultsParams({ ...CATALOGUE_DEFAULTS, kind: "all" }).has("unsolved"), false);
  assert.equal(catalogueResultsParams({ ...CATALOGUE_DEFAULTS, kind: "warmup" }).has("unsolved"), false);
});

test("problem families keep their first position and preserve every parent and variant", () => {
  const variant = { id: "Erdos1.erdos_1.variants.easy", title: "Erdős #1 — variant" };
  const unrelated = { id: "Erdos2.erdos_2", title: "Erdős #2" };
  const parent = { id: "Erdos1.erdos_1", title: "Erdős Problem #1" };
  const weak = { id: "WeierstrassCurve.Affine.Rat.weakBSD", title: "Weak BSD" };
  const strong = { id: "WeierstrassCurve.Affine.Rat.strongBSD", title: "Strong BSD" };
  const groups = groupProblemFamilies([variant, unrelated, weak, parent, strong]);
  assert.deepEqual(groups.map(({ problem }) => problem.id), [variant.id, unrelated.id, weak.id]);
  assert.deepEqual(groups[0].family, { title: parent.title, variants: [parent, variant] });
  assert.deepEqual(groups[2].family, { title: "Birch and Swinnerton-Dyer conjecture", variants: [weak, strong] });
});
