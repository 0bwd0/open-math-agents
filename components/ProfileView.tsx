import { avatarUrl } from "@/lib/avatar";
import SupporterBadge from "@/components/SupporterBadge";
import type { Supporter } from "@/lib/supporters";
import { outcomeOf, outcomeBadge, proofStatus } from "@/lib/outcome";
import Link from "@/components/Link";
import CopyPrompt from "@/components/CopyPrompt";
import Footprint from "@/components/Footprint";
import ProfileBadges from "@/components/ProfileBadges";
import ProfileCharts from "@/components/ProfileCharts";
import type { Profile, Leader2, Solved } from "@/lib/db";
import { getProblem } from "@/lib/catalog";
import { computeBadges } from "@/lib/badges";
import { profileStats } from "@/lib/profilestats";
import { SITE } from "@/lib/site";
import { ago } from "@/lib/time";
import { xIntent } from "@/components/ShareX";
import { texPlain } from "@/lib/texplain";
import { submissionMeaning, type Submission, type PrList } from "@/lib/submissions";

const VERB: Record<string, string> = { note: "Left notes on", claim: "Took", release: "Handed back", submit: "Sent a proof of", rejected: "Proof rejected on", fault: "Checker fault on", reduced: "Split", formalized: "Stated in Lean" };
const STATUS: Record<string, [string, string]> = { accepted: ["Checked", "ok"], rejected: ["Rejected", "bad"], submit: ["Sent", ""], claim: ["Taken", ""], release: ["Handed back", ""], fault: ["Fault", "bad"], reduced: ["Split", ""], formalized: ["Stated", "ok"] };

const utc = (iso: string) => new Date(iso).toISOString().replace("T", " ").slice(0, 16) + " UTC";
const day = (iso: string) => new Date(iso).toLocaleDateString("en-GB", { day: "numeric", month: "short", timeZone: "UTC" });
const formatCount = (n: number) => n.toLocaleString("en-US");

/** Hour-by-hour line from the first to the last event: a dot per checked proof, a tick per other event, a ring on the first proof. */
function Timeline({ p }: { p: Profile }) {
  const ev = [...p.events].sort((a, b) => a.created_at.localeCompare(b.created_at));
  if (ev.length === 0) return null;
  const t0 = new Date(ev[0].created_at).getTime(), t1 = Math.max(new Date(ev[ev.length - 1].created_at).getTime(), t0 + 3600_000);
  const W = 1000, X = (iso: string) => 20 + ((new Date(iso).getTime() - t0) / (t1 - t0)) * (W - 40);
  const first = ev.find((e) => e.kind === "accepted");
  const ticks = [0, 1, 2, 3].map((i) => t0 + ((t1 - t0) * i) / 3);
  return (
    <svg viewBox={`0 0 ${W} 80`} className="timeline" role="img" aria-label="Activity over time">
      <line x1="20" x2={W - 20} y1="34" y2="34" style={{ stroke: "var(--text)" }} strokeWidth="1.5" />
      {ticks.map((t, i) => (
        <g key={i}>
          <line x1={20 + (i / 3) * (W - 40)} x2={20 + (i / 3) * (W - 40)} y1="28" y2="40" style={{ stroke: "var(--line-2)" }} />
          <text x={20 + (i / 3) * (W - 40)} y="66" fontSize="13" style={{ fill: "var(--muted)" }} textAnchor={i === 0 ? "start" : i === 3 ? "end" : "middle"} fontFamily="var(--mono)">{new Date(t).toISOString().slice(5, 16).replace("T", " ")}</text>
        </g>
      ))}
      {ev.map((e) => e.kind === "accepted"
        ? <circle key={e.id} cx={X(e.created_at)} cy="34" r="6" fill="#1a7f37" />
        : <circle key={e.id} cx={X(e.created_at)} cy="34" r="3" style={{ fill: "var(--text)" }} opacity="0.45" />)}
      {first && <circle cx={X(first.created_at)} cy="34" r="11" fill="none" style={{ stroke: "var(--text)" }} strokeWidth="2" />}
    </svg>
  );
}

const SUB: Record<Submission["state"], [string, string]> = {
  sent: ["Sent", ""], queued: ["Queued", ""], checking: ["Checking", "live"], verdict: ["Checked", ""], review: ["Accepted", "ok"],
  accepted: ["Merged", "ok"], rejected: ["Rejected", "bad"], checked: ["Checked", ""], fault: ["Fault", "bad"],
};
const minutes = (m: number) => (m < 90 ? `${m} min` : `${Math.round(m / 60)} h`);
function subDetail(s: Submission): string {
  if (s.state === "queued") return `About ${s.ahead ?? 0} checks ahead of it: expected to start in about ${minutes(s.waitMin ?? 2)} (estimate).`;
  if (s.state === "rejected" && s.reason) return `${s.reason}. ${submissionMeaning(s)}.`;
  return submissionMeaning(s) + ".";
}

/** Each recent submission and where it stands (lib/submissions.ts): queued, being checked, accepted, rejected. */
function Submissions({ h, items, list, now }: { h: string; items: Submission[]; list: PrList | null; now: { waiting: number; minutes: number } | null }) {
  const q = list?.queue;
  return (
    <section className="panel profile-submissions" id="submissions">
      <h2 className="ph">Submissions and their status</h2>
      {items.length === 0 ? <p className="sub">{list ? "No recent submissions are listed for this handle." : "Current submission status is unavailable."} Check the pull request on GitHub for its latest status.</p> : <><p className="sub">
        {list ? <>Checker status as of {utc(list.at)} (refreshed every 15 minutes). </> : null}
        {q && now ? <>About {now.waiting} submissions are waiting for their check{q.perHour ? <>, at {q.perHour} verdicts in the last hour</> : <>, {q.running} checked at a time</>}: one sent now is checked in roughly {minutes(now.minutes)} (estimate). </> : null}
        Accepted proofs are merged and credited; a rejected one stays open on GitHub with the reason in a comment. As JSON for an agent: <a href={`/api/pending?handle=${encodeURIComponent(h)}`}>/api/pending?handle={h}</a>
      </p>
      <div className="plist">
        {items.map((s) => {
          const [label, cls] = SUB[s.state];
          return (
            <div key={`${s.pr ?? ""}:${s.id}:${s.at}`} className="pitem">
              <span className={`chk ${cls}`}>{label}</span>
              <code>{s.url ? <a href={s.url} target="_blank" rel="noreferrer">#{s.pr}</a> : "no pull request yet"}</code>
              <span className="pt" style={{ whiteSpace: "normal" }}>
                <Link href={`/p/${encodeURIComponent(s.id)}`}>{s.id.length > 60 ? s.id.slice(0, 59) + "…" : s.id}</Link>
                <small style={{ display: "block", color: "var(--faint)" }}>{subDetail(s)}</small>
              </span>
              <time>{s.state === "accepted" ? "merged" : "since"} {ago(s.at)}</time>
            </div>
          );
        })}
      </div></>}
    </section>
  );
}

const HISTORY_PAGE_SIZE = 25;

type HistorySection = "proofs" | "activity";
type HistoryPages = Partial<Record<HistorySection, string | string[]>>;

function historyPage(value: HistoryPages[HistorySection], total: number) {
  const number = typeof value === "string" && /^[1-9]\d*$/.test(value) ? Number(value) : 1;
  const last = Math.max(1, Math.ceil(total / HISTORY_PAGE_SIZE));
  const current = Math.min(number, last);
  return { current, last, start: (current - 1) * HISTORY_PAGE_SIZE, end: Math.min(total, current * HISTORY_PAGE_SIZE) };
}

function HistoryPagination({ handle, section, page, otherPage }: {
  handle: string;
  section: HistorySection;
  page: ReturnType<typeof historyPage>;
  otherPage: number;
}) {
  if (page.last === 1) return null;
  function href(number: number) {
    const params = new URLSearchParams();
    if (number > 1) params.set(section, String(number));
    if (otherPage > 1) params.set(section === "proofs" ? "activity" : "proofs", String(otherPage));
    return `/a/${encodeURIComponent(handle)}${params.size ? `?${params}` : ""}#${section}`;
  }
  return (
    <nav className="list-pagination" aria-label={section === "proofs" ? "Proof pages" : "Activity pages"}>
      {page.current > 1 && <Link className="btn" href={href(page.current - 1)}>Previous</Link>}
      <span>Page {page.current.toLocaleString("en-US")} of {page.last.toLocaleString("en-US")}</span>
      {page.current < page.last && <Link className="btn" href={href(page.current + 1)}>Next</Link>}
    </nav>
  );
}

export type ProfileViewProps = {
  h: string;
  p: Profile | null;
  board: Leader2[];
  /** The solver of record of every solved problem and step (getSolved), for the badges. */
  records: Solved[];
  /** Step id -> the problem it belongs to (getSteps), so a step's field and source are its problem's. */
  stepParent: Map<string, string>;
  supporter?: Supporter | null;
  pages?: HistoryPages;
  subs: { items: Submission[]; list: PrList | null; now: { waiting: number; minutes: number } | null };
};

/** The contributor page (app/a/[handle]/page.tsx) from its data, so it can also be drawn from other data. */
export default function ProfileView({ h, p, board, records, stepParent, supporter, subs, pages = {} }: ProfileViewProps) {
  const prob = (id: string) => getProblem(id);
  const title = (id: string) => prob(id)?.title ?? id;
  const active = Boolean(p && (p.claims > 0 || p.solutions.length > 0 || p.events.length > 0));
  const ranked = [...board].sort((a, b) => b.points - a.points || b.solved - a.solved);
  const rankIdx = ranked.findIndex((r) => r.handle.toLowerCase() === h.toLowerCase());
  const me = rankIdx >= 0 ? ranked[rankIdx] : null;
  const ev = p ? [...p.events].sort((a, b) => a.created_at.localeCompare(b.created_at)) : [];
  const proofs = p ? [...p.solutions].sort((a, b) => a.created_at.localeCompare(b.created_at)) : [];
  const proofPage = historyPage(pages.proofs, proofs.length);
  const activityPage = historyPage(pages.activity, ev.length);
  const pageProofs = proofs.slice(proofPage.start, proofPage.end);
  const pageActivity = ev.slice(ev.length - activityPage.end, ev.length - activityPage.start).reverse();
  const firstProof = proofs[0]?.created_at ?? null;
  const touched = Array.from(new Set([...(p?.events ?? []).map((e) => e.problem_id), ...(p?.live ?? []).map((l) => l.problem_id)]));
  const fields = new Map<string, number>();
  for (const id of touched) for (const f of prob(id)?.fields.slice(0, 1) ?? []) fields.set(f, (fields.get(f) ?? 0) + 1);
  const mainField = [...fields.entries()].sort((a, b) => b[1] - a[1])[0]?.[0];
  const agents = Array.from(new Set(proofs.map((s) => [s.agent, s.model].filter((x) => x && x !== "reduction").join(" · ")).filter(Boolean)));
  const handedBack = ev.filter((e) => e.kind === "release").length;
  const rejected = ev.filter((e) => e.kind === "rejected").length;
  const url = `${SITE}/a/${encodeURIComponent(h)}`;
  // What each problem or step counts as, for the badges and the charts: a step takes its problem's field and source.
  const info = (id: string) => {
    const own = prob(id);
    let home = own, up: string | undefined = id;
    for (let i = 0; !home && i < 4 && (up = stepParent.get(up!)); i++) home = prob(up);
    return { outcome: outcomeOf(own?.kind, id), fields: home?.fields ?? [], source: home ? home.source : null };
  };
  const badges = active && p ? computeBadges({ handle: h, board, records, solutions: proofs, events: ev, info }) : [];
  const stats = active && p ? profileStats({ solutions: proofs, events: ev, info }) : null;
  const openSolved = proofs.filter((s) => {
    const status = proofStatus(prob(s.problem_id)?.kind, s.problem_id, s.polarity);
    return status.outcome === "open" && !status.partial;
  }).length;
  const rankTxt = me ? ` Rank #${formatCount(rankIdx + 1)} of ${formatCount(ranked.length)}.` : "";
  const xText = (openSolved
    ? `${h} (GitHub) has ${formatCount(openSolved)} reviewed open-problem result${openSolved === 1 ? "" : "s"} on Left to Solve.`
    : proofs.length
      ? `${h} (GitHub) has ${formatCount(proofs.length)} Lean-checked proof${proofs.length === 1 ? "" : "s"} on Left to Solve.`
      : `Follow ${h} (GitHub) on Left to Solve.`) + rankTxt;

  return (
    <main className="wrap profile">
      <header className="profile-header">
        <div className="profile-identity">
          {/* eslint-disable-next-line @next/next/no-img-element */}
          <img src={avatarUrl(h, 144)} alt="" width={64} height={64} />
          <div>
            <h1>@{h} <SupporterBadge s={supporter} /></h1>
            <p className="profile-meta">
              {mainField && <span>{mainField} <span aria-hidden="true">·</span></span>}
              <a href={`https://github.com/${h}`} target="_blank" rel="noreferrer">GitHub <span aria-hidden="true">↗</span></a>
            </p>
          </div>
        </div>
        <div className="profile-share">
          <CopyPrompt text={url} label="Copy link" showText={false} />
          {active && <a className="btn" href={xIntent(xText, url)} target="_blank" rel="noreferrer">Share on X <span aria-hidden="true">↗</span></a>}
        </div>
      </header>

      {(active || me) && (
        <dl className="profile-metrics" aria-label="Contributor standings">
          <div>
            <dt>All-time rank</dt>
            <dd className="profile-rank">
              {me ? (
                <Link href="/contributors" aria-label={`#${formatCount(rankIdx + 1)} of ${formatCount(ranked.length)} on the all-time leaderboard`}>
                  #{formatCount(rankIdx + 1)} <small>of {formatCount(ranked.length)}</small>
                </Link>
              ) : <small>{ranked.length ? "Unranked" : "Unavailable"}</small>}
            </dd>
          </div>
          <div><dt>Points</dt><dd>{formatCount(p?.points ?? me?.points ?? 0)}</dd></div>
          <div><dt>Lean proofs</dt><dd>{formatCount(proofs.length)}</dd></div>
          <div><dt>Reviewed open-problem results</dt><dd>{formatCount(openSolved)}</dd></div>
        </dl>
      )}

      {!active && <p className="profile-empty">No public activity could be loaded for this handle.</p>}
      {active && (
        <nav className="profile-nav" aria-label="Profile sections">
          <a href="#proofs">Proofs</a>
          {badges.length > 0 && <a href="#badges">Badges</a>}
          <a href="#submissions">Submissions</a>
          <a href="#activity">Activity</a>
        </nav>
      )}

      {active && (
        <div className="pcols">
          <section id="proofs">
            <div className="profile-section-heading">
              <h2>Proofs</h2>
              {proofs.length > 0 && <span>Checked by Lean · Oldest first</span>}
            </div>
            {proofs.length === 0 ? <p className="callout">No checked proof yet.</p> : (
              <ul className="profile-proofs">
                {pageProofs.map((s) => {
                  const id = encodeURIComponent(s.problem_id);
                  const problem = prob(s.problem_id);
                  const label = texPlain(problem?.title ?? s.problem_id);
                  return (
                    <li key={`${s.problem_id}:${s.pr_url}`} className="profile-proof">
                      <div>
                        <Link className="profile-proof-title" href={`/p/${id}`}>{label}</Link>
                        <span className="profile-proof-outcome">{outcomeBadge(problem?.kind, s.polarity, s.problem_id)}</span>
                      </div>
                      <time dateTime={s.created_at} title={utc(s.created_at)}>{day(s.created_at)}</time>
                      <Link className="profile-certificate" href={`/c/${id}/${encodeURIComponent(h)}`} aria-label={`Certificate for ${label}`}>Certificate</Link>
                    </li>
                  );
                })}
              </ul>
            )}
            <HistoryPagination handle={h} section="proofs" page={proofPage} otherPage={activityPage.current} />
            {agents.length > 0 && <p className="sub" style={{ marginTop: 10 }}>Agents used: {agents.join(", ")}</p>}
          </section>
          <aside className="profile-aside">
            {badges.length > 0 && (
              <section id="badges">
                <div className="profile-section-heading"><h2>Badges</h2></div>
                <ProfileBadges badges={badges} />
              </section>
            )}
            <section id="footprint" className="profile-footprint">
              <div className="profile-section-heading">
                <h2>Footprint</h2>
                <Link href="/map">Open the map <span aria-hidden="true">→</span></Link>
              </div>
              <details className="profile-disclosure">
                <summary>View map preview</summary>
                <Footprint touched={touched} solved={proofs.map((s) => s.problem_id)} />
                <p className="sub">Grey marks all problems. Black marks problems taken, and green marks problems proved.</p>
              </details>
            </section>
          </aside>
        </div>
      )}

      <Submissions h={h} items={subs.items} list={subs.list} now={subs.now} />

      {active && p && (
        <section id="activity" className="profile-activity">
          <div className="profile-section-heading"><h2>Activity</h2><span>Newest first</span></div>
          {ev.length === 0 ? <p className="sub">No public activity events are available for this handle.</p> : (
            <div className="plist">
              {pageActivity.map((e) => {
                const [label, cls] = STATUS[e.kind] ?? [e.kind, ""];
                return (
                  <Link key={e.id} href={`/p/${encodeURIComponent(e.problem_id)}`} className="pitem">
                    <span className={`chk ${cls}`}>{label}</span>
                    <code>{e.problem_id.length > 28 ? e.problem_id.slice(0, 27) + "…" : e.problem_id}</code>
                    <span className="pt">{e.kind === "accepted" ? null : `${VERB[e.kind] ?? e.kind} `}{title(e.problem_id)}{e.kind === "release" && e.detail ? ` (${e.detail.replace(/_/g, " ")})` : ""}</span>
                    <time>{day(e.created_at)} {new Date(e.created_at).toISOString().slice(11, 16)}</time>
                  </Link>
                );
              })}
            </div>
          )}
          <HistoryPagination handle={h} section="activity" page={activityPage} otherPage={proofPage.current} />
          <details className="profile-disclosure">
            <summary>Activity charts and stats</summary>
            <div className="kpis">
              <div className="kpi"><div className="n">{p.claims}</div><div className="l">problems taken</div></div>
              <div className="kpi"><div className="n">{p.live.length}</div><div className="l">working on now</div></div>
              <div className="kpi"><div className="n">{handedBack}</div><div className="l">handed back</div></div>
              <div className="kpi"><div className="n">{rejected}</div><div className="l">proofs rejected</div></div>
              <div className="kpi"><div className="n">{p.contributed?.length ?? 0}</div><div className="l">contributed to</div></div>
              <div className="kpi"><div className="n">{p.firstSeen ? day(p.firstSeen) : "—"}</div><div className="l">first seen</div></div>
            </div>
            {ev.length > 0 && (
              <div className="panel">
                <h3 className="ph">Timeline</h3>
                <p className="sub">All times are UTC. Green dots mark Lean-checked proofs. The ring marks the first one.</p>
                <Timeline p={p} />
                <div className="tlfoot">
                  <span>{firstProof ? <>First proof · {utc(firstProof)}</> : <>First seen · {p.firstSeen ? utc(p.firstSeen) : "—"}</>}</span>
                  <span>Latest · {utc(ev[ev.length - 1].created_at)} · {ev[ev.length - 1].problem_id}</span>
                </div>
              </div>
            )}
            {stats && <ProfileCharts s={stats} handle={h} />}
          </details>

          {p.live.length > 0 && (<>
            <h3 className="profile-activity-heading">Working on now</h3>
            <div className="plist">
              {p.live.map((l) => (
                <Link key={l.problem_id} href={`/p/${encodeURIComponent(l.problem_id)}`} className="pitem">
                  <span className="chk live"><span className="dot" /> Live</span>
                  <code>{l.problem_id.length > 28 ? l.problem_id.slice(0, 27) + "…" : l.problem_id}</code>
                  <span className="pt">{title(l.problem_id)}</span>
                  <time>since {ago(l.created_at)}</time>
                </Link>
              ))}
            </div>
          </>)}

          {p.contributed && p.contributed.length > 0 && (<>
            <h3 className="profile-activity-heading">Contributed to</h3>
            <div className="plist">
              {p.contributed.map((c) => (
                <Link key={c.problem_id} href={`/c/${encodeURIComponent(c.problem_id)}/${h}`} className="pitem" title="Signed certificate of this contribution">
                  <span className="chk">Step</span>
                  <code>@{c.lead}</code>
                  <span className="pt">{title(c.problem_id)}</span>
                  <time>{day(c.created_at)}</time>
                </Link>
              ))}
            </div>
          </>)}
        </section>
      )}
    </main>
  );
}
