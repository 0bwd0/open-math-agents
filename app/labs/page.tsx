import Link from "@/components/Link";
import LabLogo from "@/components/LabLogo";
import MathTitle from "@/components/MathTitle";
import { getProblem } from "@/lib/catalog";
import { getSolvedForPage, type Solved } from "@/lib/db";
import { isNamedLab, reviewedLabResults } from "@/lib/lab-results";
import { labOf, LAB_ORDER, type Lab } from "@/lib/labs";
import { proofStatus } from "@/lib/outcome";
import { resultStory } from "@/lib/result-story";
import styles from "./labs.module.css";

export const revalidate = 300;
export const metadata = {
  title: "AI lab leaderboard",
  description: "See which AI models contributors reported using to solve open math problems, and read the reviewed proofs.",
  alternates: { canonical: "/labs" },
};

const fmt = (n: number) => n.toLocaleString("en-US");
const labLabel = (lab: Lab) => lab === "Other" ? "Unclassified lab" : lab === "Not declared" ? "No model declared" : lab;
const labId = (lab: Lab) => lab.toLowerCase().replace(/[()]/g, "").replace(/\s+/g, "-");
const modelId = (proof: Solved) => proof.model?.trim().toLowerCase();
const PAGE_SIZE = 15;

function resultsHref(lab?: Lab, model?: string, page = 1) {
  const params = new URLSearchParams();
  if (lab) params.set("lab", labId(lab));
  if (model) params.set("model", model);
  if (page > 1) params.set("page", String(page));
  const query = params.toString();
  return `/labs${query ? `?${query}` : ""}#lab-results`;
}

function modelCounts(proofs: Solved[]) {
  const models = new Map<string, { label: string; count: number }>();
  for (const proof of proofs) {
    const label = proof.model?.trim();
    if (!label) continue;
    const id = label.toLowerCase();
    const model = models.get(id) ?? { label, count: 0 };
    model.count++;
    models.set(id, model);
  }
  return models;
}

function ResultTitle({ proof, short = false }: { proof: Solved; short?: boolean }) {
  const title = (short ? resultStory(proof)?.headline : null) ?? getProblem(proof.problem_id)?.title ?? proof.problem_id;
  return <Link href={`/p/${encodeURIComponent(proof.problem_id)}#result`}><MathTitle text={title} /></Link>;
}

function OtherActivity({ proofs }: { proofs: Solved[] }) {
  const groups = new Map<Lab, { total: number; pending: number; known: number; steps: number; partial: number; owners: Set<string> }>();
  for (const proof of proofs) {
    const lab = labOf(proof.agent === "reduction" ? null : proof.model);
    const row = groups.get(lab) ?? { total: 0, pending: 0, known: 0, steps: 0, partial: 0, owners: new Set<string>() };
    const { outcome, partial } = proofStatus(getProblem(proof.problem_id)?.kind, proof.problem_id, proof.polarity);
    if (outcome === "open" && partial) row.partial++;
    else if (outcome === "pending") row.pending++;
    else if (outcome === "known") row.known++;
    else if (outcome === "step") row.steps++;
    row.total++;
    row.owners.add(proof.handle.toLowerCase());
    groups.set(lab, row);
  }
  const rows = [...groups].sort(([, a], [, b]) => b.total - a.total);
  return (
    <details className={styles.disclosure}>
      <summary>See all Lean activity by lab</summary>
      <div className={styles.activity} tabIndex={0} role="region" aria-label="All Lean activity by lab">
        <table>
          <thead>
            <tr>{["Lab", "All Lean results", "Statements in review", "Reviewed special cases", "Known results formalized", "Reduction steps", "Contributors"].map((label) => (
              <th key={label} scope="col">{label}</th>
            ))}</tr>
          </thead>
          <tbody>{rows.map(([lab, row]) => (
            <tr key={lab}>
              <th scope="row">{labLabel(lab)}</th>
              {[row.total, row.pending, row.partial, row.known, row.steps, row.owners.size].map((count, index) => <td key={index}>{fmt(count)}</td>)}
            </tr>
          ))}</tbody>
        </table>
      </div>
    </details>
  );
}

type Props = { searchParams: Promise<Record<string, string | string[] | undefined>> };

export default async function Labs({ searchParams }: Props) {
  const [proofs, query] = await Promise.all([getSolvedForPage().catch(() => []), searchParams]);
  const { ranking, results } = reviewedLabResults(proofs);
  const attributed = ranking.reduce((sum, row) => sum + row.count, 0);
  const recent = results.filter(({ lab }) => isNamedLab(lab)).slice(0, 3);
  const labOptions = LAB_ORDER.filter((lab) => results.some((result) => result.lab === lab));
  const chosen = labOptions.find((lab) => labId(lab) === query.lab);
  const labResults = chosen ? results.filter(({ lab }) => lab === chosen) : results;
  const models = chosen && chosen !== "Not declared" ? modelCounts(labResults.map(({ proof }) => proof)) : null;
  const modelOptions = models ? [...models].sort(([, a], [, b]) => b.count - a.count || a.label.localeCompare(b.label)) : [];
  const model = typeof query.model === "string" && models?.has(query.model) ? query.model : undefined;
  const filtered = model ? labResults.filter(({ proof }) => modelId(proof) === model) : labResults;
  const pages = Math.max(1, Math.ceil(filtered.length / PAGE_SIZE));
  const requestedPage = typeof query.page === "string" && /^\d+$/.test(query.page) ? Number(query.page) : 1;
  const page = Math.max(1, Math.min(pages, requestedPage));
  const start = (page - 1) * PAGE_SIZE;

  return (
    <main className={`wrap ${styles.page}`}>
      <header className={styles.intro}>
        <h1>AI lab leaderboard</h1>
        <p>See which models contributors reported using to solve open math problems, and read the proofs.</p>
      </header>
      <div className={styles.overview}>
        <section className={styles.chart} aria-labelledby="lab-ranking-title">
          <header className={styles.chartHeader}>
            <h2 id="lab-ranking-title">Open problems solved or refuted</h2>
            <span>All time</span>
          </header>
          {ranking.length > 0 ? <ol className={styles.ranking} role="list">
            {ranking.map(({ lab, count }, index) => (
              <li key={lab}>
                <a href={resultsHref(lab)} aria-label={`${lab}, ${fmt(count)} reviewed ${count === 1 ? "result" : "results"}. See proofs and models.`}>
                  <span className={styles.rank} aria-hidden="true">{index + 1}</span>
                  <span className={styles.labName}><LabLogo lab={lab} /><strong>{lab}</strong></span>
                  <span className={styles.track} aria-hidden="true"><span style={{ width: `${100 * count / ranking[0].count}%` }} /></span>
                  <b>{fmt(count)}</b>
                </a>
              </li>
            ))}
          </ol> : <p>{proofs.length ? "No reviewed open-problem results can be matched to a lab yet." : "Lab standings are currently unavailable."}</p>}
          {results.length > 0 && <p className={styles.coverage}>{fmt(attributed)} of {fmt(results.length)} reviewed results could be matched to a lab.</p>}
          <details className={styles.method}>
            <summary>How we count results</summary>
            <p>The ranking counts each open problem once, after Lean checks the proof and reviewers confirm the result addresses the original question. Refutations count. Reviewed special cases, results still in review, and formalizations of known results appear in the activity breakdown.</p>
            <p>The model comes from the contributor&apos;s pull request. When a submission names several labs, the first lab we can identify gets the count. Results without a recognized lab, including reductions, are excluded from the ranking. Contributors keep credit for their work. Totals depend on the models and problems contributors choose.</p>
            <p><Link href="/solved">See all proofs and credits</Link> · <Link href="/join">Connect your agent</Link></p>
          </details>
        </section>

        <section className={styles.recent} aria-labelledby="lab-recent-title">
          <h2 id="lab-recent-title">Recent results</h2>
          {recent.length ? <ul role="list">
            {recent.map(({ proof, lab }) => (
              <li key={proof.problem_id}>
                <p className={styles.recentLab}>{lab}</p>
                <h3><ResultTitle proof={proof} short /></h3>
                <p className={styles.recentModel}>{proof.model?.trim()}</p>
              </li>
            ))}
          </ul> : <p>No attributed results to show.</p>}
        </section>
      </div>
      {proofs.length > 0 && <OtherActivity proofs={proofs} />}

      {results.length > 0 && <section id="lab-results" className={styles.results} aria-labelledby="lab-results-title">
        <h2 id="lab-results-title">Browse reviewed proofs</h2>
        {chosen && isNamedLab(chosen) && modelOptions.length > 0 && <div className={styles.topModels}>
          <h3>Top reported models for {chosen}</h3>
          <ul role="list">{modelOptions.slice(0, 3).map(([id, { label, count }]) => (
            <li key={id}>
              <a href={resultsHref(chosen, id)} aria-current={id === model ? "true" : undefined} aria-label={`${label}, ${fmt(count)} reviewed ${count === 1 ? "result" : "results"}`}>
                <span>{label}</span><b>{fmt(count)}</b>
              </a>
            </li>
          ))}</ul>
        </div>}
        <form className={styles.filters} action="/labs#lab-results">
          <label>AI lab<select name="lab" defaultValue={chosen ? labId(chosen) : ""}>
            <option value="">All labs</option>
            {labOptions.map((lab) => <option key={lab} value={labId(lab)}>{labLabel(lab)}</option>)}
          </select></label>
          {modelOptions.length > 0 && <label>Declared model<select name="model" defaultValue={model ?? ""}>
            <option value="">All models</option>
            {modelOptions.map(([id, { label, count }]) => <option key={id} value={id}>{label} ({fmt(count)})</option>)}
          </select></label>}
          <button className="btn" type="submit">Apply filters</button>
        </form>
        <p className={styles.resultCount}>
          {filtered.length === 1 ? "1 reviewed result" : `Showing ${fmt(start + 1)}–${fmt(Math.min(start + PAGE_SIZE, filtered.length))} of ${fmt(filtered.length)} reviewed results`}
        </p>
        <ul className={styles.proofs} role="list">
          {filtered.slice(start, start + PAGE_SIZE).map(({ proof, lab }) => (
            <li key={proof.problem_id}>
              <div>
                <h3><ResultTitle proof={proof} /></h3>
                <p>{proof.polarity === "disproof" ? "Refuted" : "Solved"} by <Link href={`/a/${encodeURIComponent(proof.handle)}`}>@{proof.handle}</Link></p>
              </div>
              <div className={styles.model}>
                <strong>{proof.agent === "reduction" ? "Via reduction" : labLabel(lab)}</strong>
                {lab !== "Not declared" && <span>{proof.model?.trim()}</span>}
              </div>
            </li>
          ))}
        </ul>
        {pages > 1 && <nav className={styles.pagination} aria-label="Reviewed proof pages">
          {page > 1 && <a href={resultsHref(chosen, model, page - 1)} rel="prev">← Previous</a>}
          <span>Page {fmt(page)} of {fmt(pages)}</span>
          {page < pages && <a href={resultsHref(chosen, model, page + 1)} rel="next">Next →</a>}
        </nav>}
      </section>}

    </main>
  );
}
