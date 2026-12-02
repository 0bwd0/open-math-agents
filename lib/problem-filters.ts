export const PROBLEM_KINDS = [
  ["open", "Open problems: find a proof"],
  ["unformalized", "Open, needs a Lean statement"],
  ["known", "Known results: formalize the proof"],
  ["warmup", "Warm-ups"],
  ["all", "Everything"],
] as const;

export const PROBLEM_SORTS = ["famous", "active", "easiest", "hardest", "prize"] as const;
export type ProblemFilters = {
  q: string;
  kind: string;
  source: string;
  field: string;
  sort: "default" | typeof PROBLEM_SORTS[number];
};

export const DEFAULT_PROBLEM_FILTERS: ProblemFilters = { q: "", kind: "open", source: "all", field: "all", sort: "default" };
export const PROBLEM_PAGE_SIZE = 30;

export function problemFilterParams(filters: ProblemFilters, defaults = DEFAULT_PROBLEM_FILTERS) {
  const params = new URLSearchParams();
  for (const key of ["q", "kind", "source", "field", "sort"] as const) {
    const value = filters[key].trim();
    if (value !== defaults[key]) params.set(key, value);
  }
  return params;
}

export function readProblemFilters(params: Pick<URLSearchParams, "get">, sources: string[], fields: string[]): ProblemFilters {
  const kind = params.get("kind");
  const source = params.get("source");
  const field = params.get("field");
  const sort = PROBLEM_SORTS.find((value) => value === params.get("sort"));
  return {
    q: (params.get("q") ?? "").trim(),
    kind: PROBLEM_KINDS.find(([value]) => value === kind)?.[0] ?? "open",
    source: source && sources.includes(source) ? source : "all",
    field: field && fields.includes(field) ? field : "all",
    sort: sort ?? "default",
  };
}

export const CATALOGUE_KINDS = [
  ["open", "Open problems"],
  ["unformalized", "Need a Lean statement"],
  ["known", "Formalize a known result"],
  ["warmup", "Warm-up exercises"],
  ["all", "All problems"],
] as const;

/** An omitted kind lets text search cover the catalogue and browsing show open problems. */
export const CATALOGUE_DEFAULTS: ProblemFilters = { ...DEFAULT_PROBLEM_FILTERS, kind: "" };

export function readCatalogueFilters(params: Pick<URLSearchParams, "get">, sources: string[], fields: string[]): ProblemFilters {
  const filters = readProblemFilters(params, sources, fields);
  return { ...filters, kind: PROBLEM_KINDS.some(([kind]) => kind === params.get("kind")) ? filters.kind : "" };
}

export function catalogueResultsParams(filters: ProblemFilters) {
  const params = problemFilterParams(filters, CATALOGUE_DEFAULTS);
  const searching = Boolean(filters.q.trim());
  const kind = filters.kind || (searching ? "all" : "open");
  params.set("kind", kind);
  if (!searching) {
    params.set("group", "1");
    // Completed warm-ups are still useful as practice exercises.
    if (kind !== "all" && kind !== "warmup") params.set("unsolved", "1");
    if (filters.sort === "default") params.set("sort", kind === "all" ? "famous" : "easiest");
  }
  return params;
}
