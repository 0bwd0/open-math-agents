"use client";
import { useEffect, useRef, useState } from "react";
import ProblemRow, { type RowData } from "./ProblemRow";
import { CATALOGUE_DEFAULTS, CATALOGUE_KINDS, DEFAULT_PROBLEM_FILTERS, PROBLEM_KINDS, PROBLEM_PAGE_SIZE, catalogueResultsParams, problemFilterParams, readCatalogueFilters, type ProblemFilters } from "@/lib/problem-filters";

import styles from "./problem-search.module.css";

type Results = { total: number; items: RowData[] };
type Props = { sources: string[]; fields: string[]; initial: Results | null; counts?: Record<string, number>; remaining?: Record<string, number>; initialSource?: string; initialKind?: string; initialFilters?: ProblemFilters; syncUrl?: boolean };

async function fetchResults(query: string, offset: number, signal: AbortSignal): Promise<Results> {
  const params = new URLSearchParams(query);
  params.set("limit", String(PROBLEM_PAGE_SIZE));
  params.set("offset", String(offset));
  const response = await fetch(`/api/problems?${params}`, { signal });
  if (!response.ok) throw new Error("Search unavailable");
  return response.json();
}

export default function Search({ sources, fields, initial, counts, remaining, initialSource, initialKind, initialFilters, syncUrl }: Props) {
  const [filters, setFilters] = useState(() => initialFilters ?? {
    ...DEFAULT_PROBLEM_FILTERS, source: initialSource ?? "all", kind: initialKind ?? "open",
  });
  const [data, setData] = useState(initial);
  const [pageError, setPageError] = useState(false);
  const [moreLoading, setMoreLoading] = useState(false);
  const [retry, setRetry] = useState(0);
  const moreRequest = useRef<AbortController | null>(null);
  const { kind, q, source, field, sort } = filters;
  const urlQuery = problemFilterParams(filters, CATALOGUE_DEFAULTS).toString();
  const browseKind = kind || (q.trim() ? "all" : "open");
  const query = (syncUrl ? catalogueResultsParams(filters) : new URLSearchParams({ kind, source, field, ...(q.trim() && { q: q.trim() }), ...(sort !== "default" && { sort }) })).toString();
  const [loadedQuery, setLoadedQuery] = useState(query);
  const [failedQuery, setFailedQuery] = useState(initial ? null : query);
  const initialQuery = useRef(query);

  function change<K extends keyof ProblemFilters>(key: K, value: ProblemFilters[K]) {
    const next = { ...filters, [key]: value };
    if (syncUrl) {
      const params = problemFilterParams(next, CATALOGUE_DEFAULTS).toString();
      if (params !== urlQuery) window.history.replaceState(window.history.state, "", `/problems${params ? `?${params}` : ""}`);
    }
    setFilters(next);
  }

  useEffect(() => {
    if (!syncUrl) return;
    const restore = () => setFilters(readCatalogueFilters(new URLSearchParams(window.location.search), sources, fields));
    window.addEventListener("popstate", restore);
    return () => window.removeEventListener("popstate", restore);
  }, [syncUrl, sources, fields]);

  useEffect(() => {
    if (query === initialQuery.current && retry === 0) {
      setData(initial);
      setLoadedQuery(query);
      setFailedQuery(initial ? null : query);
      return;
    }
    const controller = new AbortController();
    const timeout = setTimeout(async () => {
      try {
        const results = await fetchResults(query, 0, controller.signal);
        if (controller.signal.aborted) return;
        setData(results);
        setLoadedQuery(query);
        setFailedQuery(null);
      } catch {
        if (!controller.signal.aborted) setFailedQuery(query);
      }
    }, 180);
    return () => { clearTimeout(timeout); controller.abort(); };
  }, [query, initial, retry]);

  useEffect(() => {
    setPageError(false);
    setMoreLoading(false);
    return () => moreRequest.current?.abort();
  }, [query]);

  async function more() {
    if (!data || moreLoading) return;
    const controller = new AbortController();
    moreRequest.current = controller;
    setMoreLoading(true);
    setPageError(false);
    try {
      const results = await fetchResults(query, data.items.length, controller.signal);
      if (!controller.signal.aborted) setData({ total: results.total, items: [...data.items, ...results.items] });
    } catch {
      if (!controller.signal.aborted) setPageError(true);
    } finally {
      if (!controller.signal.aborted) setMoreLoading(false);
    }
  }

  const failed = failedQuery === query;
  const current = !failed && loadedQuery === query ? data : null;
  const activeFilters = Number(source !== "all") + Number(field !== "all") + Number(sort !== "default");
  const sortLabel = q.trim() ? "Most relevant" : syncUrl && browseKind !== "all" ? "Easiest first" : "Most famous first";
  const searchBox = <input className="input q" type="search" placeholder="Search by name, topic, or problem number"
    value={q} onChange={(e) => change("q", e.target.value)} aria-label="Search problems" />;
  const selects = <>
    <select className="select" value={source} onChange={(e) => change("source", e.target.value)} aria-label="Source">
      <option value="all">All sources</option>
      {sources.map((s) => <option key={s} value={s}>{s}</option>)}
    </select>
    <select className="select" value={field} onChange={(e) => change("field", e.target.value)} aria-label="Field">
      <option value="all">All fields</option>
      {fields.map((s) => <option key={s} value={s}>{s}</option>)}
    </select>
    <select className="select" value={sort} onChange={(e) => change("sort", e.target.value as ProblemFilters["sort"])} aria-label="Sort">
      <option value="default">{sortLabel}</option>
      {(sortLabel !== "Most famous first" || sort === "famous") && <option value="famous">Most famous first</option>}
      <option value="active">Most agents now</option>
      {(sortLabel !== "Easiest first" || sort === "easiest") && <option value="easiest">Easiest first</option>}
      <option value="hardest">Hardest first</option>
      <option value="prize">Biggest prize</option>
    </select>
  </>;
  return (
    <div className={syncUrl ? styles.catalogue : undefined}>
      {syncUrl ? <>
        {searchBox}
        <div className={styles.choices} role="group" aria-label="Kind of work">
          {CATALOGUE_KINDS.map(([key, label]) => (
            <button key={key} type="button" className="tab" aria-pressed={browseKind === key}
              onClick={() => change("kind", key === "all" && q.trim() ? "" : key)}>{label}</button>
          ))}
        </div>
        <details className={styles.filters}>
          <summary>Filters{activeFilters > 0 ? ` (${activeFilters})` : ""}</summary>
          <div className={styles.selects}>{selects}</div>
        </details>
        {activeFilters > 0 && <div className={styles.applied} aria-label="Active filters">
          {source !== "all" && <button type="button" onClick={() => change("source", "all")} aria-label={`Clear source: ${source}`}>{source} <span aria-hidden="true">×</span></button>}
          {field !== "all" && <button type="button" onClick={() => change("field", "all")} aria-label={`Clear field: ${field}`}>{field} <span aria-hidden="true">×</span></button>}
          {sort !== "default" && <button type="button" onClick={() => change("sort", "default")} aria-label="Reset sort">Sort: {{ famous: "Most famous", active: "Most agents", easiest: "Easiest", hardest: "Hardest", prize: "Biggest prize" }[sort]} <span aria-hidden="true">×</span></button>}
        </div>}
      </> : <>
        <div className="searchbar">{searchBox}{selects}</div>
        <div className="tabs" role="group" aria-label="Kind">
          {PROBLEM_KINDS.map(([k, label]) => (
            <button key={k} className="tab" aria-pressed={kind === k} onClick={() => change("kind", k)}>
              {label}{counts?.[k] ? ` · ${counts[k].toLocaleString("en-US")}` : ""}
            </button>
          ))}
        </div>
      </>}
      {remaining && <details className={styles.catalogueCounts}>
        <summary>What’s left in the catalogue</summary>
        <dl>
          <div><dt>Open problems ready for a Lean proof</dt><dd>{remaining.open.toLocaleString("en-US")}</dd></div>
          <div><dt>Open problems needing a Lean statement</dt><dd>{remaining.unformalized.toLocaleString("en-US")}</dd></div>
          <div><dt>Known results to formalize</dt><dd>{remaining.known.toLocaleString("en-US")}</dd></div>
          <div><dt>Warm-ups</dt><dd>{remaining.warmup.toLocaleString("en-US")}</dd></div>
        </dl>
      </details>}
      {syncUrl && browseKind === "warmup" && <p className={styles.practice}>Warm-ups are practice exercises. Work through one locally or read a published proof.</p>}
      <div className="count" role="status">{failed ? "Search is temporarily unavailable." : current ? `${current.total.toLocaleString("en-US")} ${current.total === 1 ? "result" : "results"}` : "Searching…"}</div>
      {failed && <button className="btn" onClick={() => { setFailedQuery(null); setRetry((value) => value + 1); }}>Try again</button>}
      {current && <>
        <div className="results">
          {current.items.map((p) => p.family ? (
            <details key={p.id} className={styles.family}>
              <summary><span>{p.family.title}</span><span>{p.family.variants.length} related entries</span></summary>
              {p.family.variants.map((variant) => <ProblemRow key={variant.id} p={variant} selectedKind={browseKind} familyTitle={p.family!.title} />)}
            </details>
          ) : <ProblemRow key={p.id} p={p} selectedKind={syncUrl ? browseKind : undefined} />)}
          {current.items.length === 0 && <div className="row"><div><h3>Nothing matches.</h3><p>Try fewer words or another filter.</p></div></div>}
        </div>
        {pageError && <p role="status">Could not load more results. Try again.</p>}
        {current.items.length < current.total && <button className="btn more" onClick={more} disabled={moreLoading}>{moreLoading ? "Loading…" : "Show 30 more"}</button>}
      </>}
    </div>
  );
}
