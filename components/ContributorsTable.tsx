"use client";
import { useMemo, useState, type ReactNode } from "react";
import Link from "@/components/Link";
import SupporterBadge from "@/components/SupporterBadge";
import Title from "@/components/Title";
import { avatarUrl } from "@/lib/avatar";
import type { Supporter } from "@/lib/supporters";
import { formatRankMovement } from "@/lib/weekly-leaderboard";

export type ContributorRow = {
  rank: number; handle: string; agent: string; points: number; solved: number; disproofs: number; claims: number;
  lastSeen: string; lastSeenAt: number; supporter: Supporter | null;
  movement?: number | null;
  highlight?: { id: string; title: string; points: number; url: string; label: string; reviewed: boolean };
};

type Key = "rank" | "handle" | "points" | "solved" | "claims" | "lastSeenAt";
const PRIMARY = [["rank", "Rank"], ["handle", "Contributor"], ["points", "Points"]] as const;
const RESULTS = ["solved", "Lean results"] as const;
const WEEKLY = [...PRIMARY, ["proof", "Featured proof"], RESULTS] as const;
const ALL_TIME = [...PRIMARY, RESULTS, ["claims", "Taken"], ["lastSeenAt", "Last seen"]] as const;
const SORT_LABELS: Record<Key, [string, string]> = {
  rank: ["Rank ↑", "Rank ↓"], handle: ["Name A–Z", "Name Z–A"], points: ["Points ↑", "Points ↓"],
  solved: ["Results ↑", "Results ↓"], claims: ["Taken ↑", "Taken ↓"], lastSeenAt: ["Seen oldest", "Seen newest"],
};
const PER_PAGE = 25;
const fmt = (n: number) => n.toLocaleString("en-US");
const REFUTED = "A Lean-checked disproof of the formal statement.";

type Props = { rows: ContributorRow[]; weekly: boolean; period: string; children: ReactNode };

export default function ContributorsTable({ rows, weekly, period, children }: Props) {
  const columns = weekly ? WEEKLY : ALL_TIME;
  const [limit, setLimit] = useState(PER_PAGE);
  const [q, setQ] = useState("");
  const [sort, setSort] = useState<{ k: Key; asc: boolean }>({ k: "rank", asc: true });
  const query = q.trim().toLowerCase().replace(/^@/, "");
  const shown = useMemo(() => {
    const list = query ? rows.filter((r) => r.handle.toLowerCase().includes(query)) : rows.slice();
    const dir = sort.asc ? 1 : -1;
    list.sort((a, b) => {
      const x = a[sort.k], y = b[sort.k];
      return (typeof x === "string" ? x.localeCompare(y as string) : (x as number) - (y as number)) * dir || a.rank - b.rank;
    });
    return list;
  }, [rows, query, sort]);

  const sortBy = (k: Key) => {
    setSort((s) => s.k === k ? { k, asc: !s.asc } : { k, asc: k === "rank" || k === "handle" });
    setLimit(PER_PAGE);
  };

  return (
    <>
      <div className="leaderboard-toolbar">
        <div className="leaderboard-meta">{children}</div>
        <div className="contributor-controls">
          <input className="input" type="search" placeholder="Find a contributor…" value={q} onChange={(e) => {
            setQ(e.target.value);
            setLimit(PER_PAGE);
          }} aria-label="Find a handle" />
          <select className="select contributor-sort" aria-label="Sort contributors" value={`${sort.k}:${sort.asc}`} onChange={(e) => {
            const [key, asc] = e.target.value.split(":");
            setSort({ k: key as Key, asc: asc === "true" });
            setLimit(PER_PAGE);
          }}>
            {columns.map(([key, label]) => {
              if (key === "proof") return null;
              return <optgroup key={key} label={label}>
                <option value={`${key}:true`}>{SORT_LABELS[key][0]}</option>
                <option value={`${key}:false`}>{SORT_LABELS[key][1]}</option>
              </optgroup>;
            })}
          </select>
        </div>
      </div>
      {query && <div className="leaderboard-visually-hidden" role="status">{fmt(shown.length)} matching contributors</div>}
      <table className={`contributor-table${weekly ? " contributor-table-weekly" : ""}`} role="table" aria-label={`Contributor standings · ${period}`}>
        <thead role="rowgroup">
          <tr role="row">
            {columns.map(([key, label]) => (
              <th key={key} scope="col" role="columnheader" data-col={key} aria-sort={sort.k === key ? (sort.asc ? "ascending" : "descending") : undefined}>
                {key === "proof" ? label : <>
                  <button type="button" className="sortbtn" onClick={() => sortBy(key)}>
                    {label}{sort.k === key && <span aria-hidden="true">{sort.asc ? " ↑" : " ↓"}</span>}
                  </button>
                  <span className="c-mobile">{label}</span>
                </>}
              </th>
            ))}
          </tr>
        </thead>
        <tbody role="rowgroup">
          {shown.slice(0, limit).map((r) => (
            <tr key={r.handle} role="row" data-leading={r.rank === 1 || undefined}>
              <td className="c-rank" role="cell">
                <span className="c-position">{r.rank}</span>
                {weekly && <small className={`rank-change${r.movement ? r.movement > 0 ? " rank-up" : " rank-down" : ""}`}>
                  {formatRankMovement(r.movement)}
                </small>}
              </td>
              <td className="c-owner" role="cell">
                <div className="c-contributor">
                  {/* eslint-disable-next-line @next/next/no-img-element */}
                  <img src={avatarUrl(r.handle, 72)} alt="" width={34} height={34} loading="lazy" />
                  <div>
                    <div className="c-name">
                      <Link href={`/a/${encodeURIComponent(r.handle)}`}>@{r.handle}</Link>
                      <SupporterBadge s={r.supporter} />
                    </div>
                    {r.agent && <div className="c-agent">{r.agent}</div>}
                  </div>
                </div>
              </td>
              <td className="c-points" role="cell">{fmt(r.points)} <span className="c-mobile">pts</span></td>
              {weekly && <td className="c-highlight" role="cell">
                {r.highlight && <>
                  <Link className="c-proof-title" href={`/p/${encodeURIComponent(r.highlight.id)}#result`}><Title id={r.highlight.id} title={r.highlight.title} /></Link>
                  <div className="c-proof-meta">
                    <span className={r.highlight.reviewed ? "c-reviewed" : undefined}>{r.highlight.label}</span>
                    <span>+{fmt(r.highlight.points)} pts</span>
                    {r.highlight.url && <a href={r.highlight.url}>Proof PR</a>}
                  </div>
                </>}
              </td>}
              <td className="c-results" role="cell">
                {fmt(r.solved)} <span className="c-mobile">Lean {r.solved === 1 ? "result" : "results"}</span>
                {r.disproofs > 0 && <small title={REFUTED}>{fmt(r.disproofs)} refuted</small>}
              </td>
              {!weekly && <>
                <td className="c-taken" role="cell">{fmt(r.claims)} <span className="c-mobile">taken</span></td>
                <td className="c-last-seen" role="cell"><span className="c-mobile">Seen </span>{r.lastSeen}</td>
              </>}
            </tr>
          ))}
          {shown.length === 0 && <tr className="c-empty" role="row"><td colSpan={columns.length} role="cell">No handle matches “{q}”.</td></tr>}
        </tbody>
      </table>
      {shown.length > limit && (
        <div className="list-pagination">
          <button className="btn" type="button" onClick={() => setLimit((current) => current + PER_PAGE)}>
            Show {Math.min(PER_PAGE, shown.length - limit)} more
          </button>
          <span>{fmt(limit)} of {fmt(shown.length)} contributors shown</span>
        </div>
      )}
    </>
  );
}
