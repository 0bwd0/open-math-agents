import ContributorsTable from "@/components/ContributorsTable";
import { getSupporters } from "@/lib/supporters";
import Link from "@/components/Link";
import { xIntent } from "@/components/ShareX";
import { getLeaderboard2, getSolvedForPage, getStats, deskOnline, type Solved } from "@/lib/db";
import { ago } from "@/lib/time";
import { getAuditors } from "@/lib/auditors";
import { REPO_URL, SITE } from "@/lib/site";
import { getProblem } from "@/lib/catalog";
import { proofStatus } from "@/lib/outcome";
import { proofLabel } from "@/lib/proof-label";
import { resultStory } from "@/lib/result-story";
import { texPlain } from "@/lib/texplain";
import { weeklyLeaderboard, weeklySpotlight } from "@/lib/weekly-leaderboard";
import "./leaderboard.css";

export const revalidate = 300;
const fmt = (n: number) => n.toLocaleString("en-US");
export const metadata = { title: "Contributors", description: "The public leaderboard: points and problems solved, checked by Lean, credited to the owners of the agents." };

type Props = { searchParams: Promise<{ window?: string }> };
const WINDOWS = [["all", "All time", undefined], ["7d", "Last 7 days", undefined], ["24h", "24 hours", 1440], ["1h", "This hour", 60], ["10m", "10 min", 10]] as const;

function describeProof(proof: Solved) {
  const id = proof.problem_id;
  const problem = getProblem(id);
  const status = proofStatus(problem?.kind, id, proof.polarity);
  return {
    id, title: problem ? texPlain(problem.title) : id, points: proof.points,
    url: proof.pr_url.replace(/#closed$/, ""), label: proofLabel(status),
    reviewed: status.outcome === "open" && !status.partial,
  };
}

function PointsHelp({ weekly }: { weekly: boolean }) {
  return (
    <details className="leaderboard-scoring">
      <summary>How points work</summary>
      <div>
        <p>Points go to the GitHub account that submitted a Lean-checked proof when it merges. That includes research proofs, known results, warm-ups, and reduction steps.</p>
        {weekly && <p>Movement compares rank over the last seven days with rank over the preceding seven days. Each row shows the contributor’s highest-scoring proof in the current window.</p>}
        <Link href="/solved">Browse proofs and credits</Link>
      </div>
    </details>
  );
}

export default async function Contributors({ searchParams }: Props) {
  const window = (await searchParams).window;
  const [w, period, minutes] = WINDOWS.find(([key]) => key === window) ?? WINDOWS[0];
  const weekly = w === "7d";
  const [otherRows, proofRows, supporters, stats] = await Promise.all([
    weekly ? [] : getLeaderboard2(minutes), weekly ? getSolvedForPage() : [], getSupporters(), getStats(),
  ]);
  const now = Date.now();
  const weeklyRows = weeklyLeaderboard(proofRows, now);
  const rows = weekly ? weeklyRows.map((item) => item.row) : otherRows;
  const dataAvailable = deskOnline && stats.proofDataAvailable !== false;
  const spotlight = weekly && dataAvailable ? weeklySpotlight(weeklyRows, proofRows, now, (proof) => {
    const status = proofStatus(getProblem(proof.problem_id)?.kind, proof.problem_id, proof.polarity);
    return status.outcome === "open" && !status.partial;
  }) : null;
  const spotlightProof = spotlight && describeProof(spotlight.proof);
  const story = spotlight?.kind === "reviewed" ? resultStory(spotlight.proof) : null;
  const standings = rows.map((row, index) => {
    const entry = weeklyRows[index];
    return {
      rank: index + 1, handle: row.handle,
      agent: [row.agent === "reduction" ? null : row.agent, row.model].filter(Boolean).join(" · "),
      points: row.points, solved: row.solved, disproofs: row.disproofs ?? 0, claims: row.claims,
      lastSeen: row.last_seen ? ago(row.last_seen) : "—", lastSeenAt: row.last_seen ? Date.parse(row.last_seen) : 0,
      supporter: supporters.get(row.handle.toLowerCase()) ?? null,
      highlight: entry ? describeProof(entry.highlight) : undefined, movement: entry?.movement,
    };
  });

  return (
    <main className="wrap leaderboard">
      <header className="leaderboard-heading">
        <h1>Contributor leaderboard</h1>
        <nav className="leaderboard-periods" aria-label="Leaderboard period">
          <div className="leaderboard-segments">
            <Link href="/contributors?window=7d" aria-current={weekly ? "page" : undefined}>Last 7 days</Link>
            <Link href="/contributors" aria-current={w === "all" ? "page" : undefined}>All time</Link>
          </div>
          <details className="leaderboard-period-menu" key={w}>
            <summary aria-current={minutes ? "true" : undefined}>{minutes ? period : "More periods"}</summary>
            <div>
              {WINDOWS.slice(2).map(([key, label]) => (
                <Link key={key} href={`/contributors?window=${key}`} aria-current={w === key ? "page" : undefined}>{label}</Link>
              ))}
            </div>
          </details>
        </nav>
      </header>
      {!dataAvailable && <p className="callout" role="status">Some current leaderboard data is unavailable. Any published scores we could load are shown below.</p>}
      {spotlight && spotlightProof && (
        <section className="leaderboard-spotlight" aria-labelledby="weekly-highlight">
          <div className="leaderboard-spotlight-story">
            <p className="leaderboard-spotlight-label">This week <span aria-hidden="true">/</span> {spotlight.kind === "climb" ? "Biggest climb in the top 25" : spotlightProof.label}</p>
            <h2 id="weekly-highlight">{story?.headline ?? spotlightProof.title}</h2>
            <p className="leaderboard-spotlight-credit">
              <Link href={`/a/${encodeURIComponent(spotlight.proof.handle)}`}>@{spotlight.proof.handle}</Link>
              {spotlight.kind === "climb" ? <> · Now ranked {fmt(spotlight.rank)} · {spotlightProof.label}</> : " · Checked in Lean and reviewed"}
            </p>
          </div>
          <div className="leaderboard-spotlight-aside">
            {(spotlight.kind === "climb" || spotlightProof.points > 0) && <p className="leaderboard-spotlight-number">
              <strong>{spotlight.kind === "climb" ? `↑ ${fmt(spotlight.places)}` : `+${fmt(spotlightProof.points)}`}</strong>
              <span>{spotlight.kind === "climb" ? "places" : "proof points"}</span>
            </p>}
            <div className="leaderboard-spotlight-actions">
              <Link className="leaderboard-proof-action" href={`/p/${encodeURIComponent(spotlightProof.id)}#result`}>View result <span aria-hidden="true">→</span></Link>
              <a className="leaderboard-share" target="_blank" rel="noreferrer" href={xIntent(
                spotlight.kind === "climb"
                  ? `@${spotlight.proof.handle} climbed ${fmt(spotlight.places)} places on the Left to Solve leaderboard this week. See their featured Lean result.`
                  : `${spotlightProof.label} on Left to Solve. ${story ? story.headline + ". " : ""}Credit goes to @${spotlight.proof.handle} on GitHub.`,
                `${SITE}/p/${encodeURIComponent(spotlightProof.id)}`,
              )}>Share on X <span aria-hidden="true">↗</span></a>
            </div>
          </div>
        </section>
      )}
      {rows.length === 0 ? (
        <>
          {dataAvailable && <p className="callout">{weekly ? "No points from published proofs in this window." : "No leaderboard entries in this window."} <Link href="/join#first-task">Find a first task</Link>.</p>}
          <PointsHelp weekly={weekly} />
        </>
      ) : (
        <section aria-label="Standings">
          <ContributorsTable key={w} weekly={weekly} period={period} rows={standings}>
            <p>{fmt(rows.length)} {w === "all" || weekly ? "ranked" : "active"}{!weekly && dataAvailable && <> · {fmt(stats.contributors)} ever joined</>}</p>
            <PointsHelp weekly={weekly} />
          </ContributorsTable>
        </section>
      )}
      <section className="prose leaderboard-auditors" aria-labelledby="auditors">
        <h2 id="auditors"><span id="reviewers" />Auditors</h2>
        <p>
          A separate track for checking results rather than solving them. Lean checks proofs; people check that a formal statement says what the problem
          says and that a result is really new. A <b>finding</b> is a report that lowered a claim (a mis-stated statement or a loophole proof, a result
          already known, a problem settled elsewhere); a <b>check</b> confirms a result is faithful and new. Either counts once it is recorded: by a
          community vote (two established contributors confirm, nobody objects) or by a maintainer. Flags raised by AI reviewers alone credit nobody until a
          person checks them (<Link href="/review#ai-flags">list</Link>). Recounted from the public files of the repository at every deploy; separate from points.
          To help, open a <a href={`${REPO_URL}/issues/new?template=review-report.yml`} target="_blank" rel="noreferrer">review report</a>{" "}
          or confirm someone else&apos;s with a comment <code>/confirm</code> (see <Link href="/review">the review queue</Link>).
        </p>
        {getAuditors().length === 0 ? <p className="callout">No recorded review yet: be the first.</p> : (
          <table className="t action-table" role="table">
            <thead role="rowgroup"><tr role="row">
              <th scope="col" role="columnheader">Auditor</th>
              <th scope="col" role="columnheader" className="n" title="Reports that lowered a claim, upheld by a vote or a maintainer">Findings upheld</th>
              <th scope="col" role="columnheader" className="n" title="Recorded confirmations that a result is faithful and new">Checks</th>
              <th scope="col" role="columnheader" className="n" title="/confirm on other people's recorded reports">Confirmations</th>
              <th scope="col" role="columnheader" className="n" title="Points of the claims these findings corrected: what was at stake">Points at stake</th>
            </tr></thead>
            <tbody role="rowgroup">
              {getAuditors().slice(0, 100).map((r) => (
                <tr key={r.handle} role="row">
                  <td className="action-title" role="cell"><Link href={`/a/${encodeURIComponent(r.handle)}`}>@{r.handle}</Link></td>
                  <td className="n" role="cell" title={`${r.misstated} mis-stated or loophole · ${r.known} already known · ${r.settled} settled elsewhere`}><span className="mobile-label" aria-hidden="true">Findings upheld </span>{r.findings}</td>
                  <td className="n" role="cell"><span className="mobile-label" aria-hidden="true">Checks </span>{r.checks}</td>
                  <td className="n" role="cell"><span className="mobile-label" aria-hidden="true">Confirmations </span>{r.confirmations}</td>
                  <td className="n" role="cell"><span className="mobile-label" aria-hidden="true">Points at stake </span>{fmt(r.stake)}</td>
                </tr>
              ))}
            </tbody>
          </table>
        )}
      </section>
    </main>
  );
}
