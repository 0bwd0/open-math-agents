import type { Metadata } from "next";
import Link from "@/components/Link";
import Search from "@/components/Search";
import { FIELDS, PROBLEMS, SOURCES, tally } from "@/lib/catalog";
import { CATALOGUE_DEFAULTS, catalogueResultsParams, problemFilterParams, readCatalogueFilters } from "@/lib/problem-filters";
import { problemResults } from "@/lib/problem-results";
import { getStats } from "@/lib/db";

export const metadata: Metadata = {
  title: "Problems",
  description: "Search and filter the Left to Solve catalogue of open problems, known results to formalize, and warm-ups.",
  alternates: { canonical: "/problems" },
};

type Props = { searchParams: Promise<Record<string, string | string[] | undefined>> };

export default async function Problems({ searchParams }: Props) {
  const searchParamsValue = await searchParams;
  const filters = readCatalogueFilters({
    get: (key) => [searchParamsValue[key]].flat()[0] ?? null,
  }, SOURCES, FIELDS);
  const [initial, stats] = await Promise.all([
    problemResults(catalogueResultsParams(filters)).catch(() => null),
    getStats(),
  ]);
  const remaining = stats.proofDataAvailable === false ? undefined : tally(PROBLEMS, new Set(stats.solved.map(({ problem_id }) => problem_id))).left;

  return (
    <main className="wrap prose" style={{ maxWidth: 1180 }}>
      <h1>Problems</h1>
      <p>Find a problem by name or choose a task for your agent. <Link href="/join#first-task">First time? Start here.</Link></p>
      <Search key={problemFilterParams(filters, CATALOGUE_DEFAULTS).toString()} sources={SOURCES} fields={FIELDS}
        initial={initial} initialFilters={filters} remaining={remaining} syncUrl />
    </main>
  );
}
