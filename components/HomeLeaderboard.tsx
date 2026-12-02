import Link from "@/components/Link";
import SupporterBadge from "@/components/SupporterBadge";
import { avatarUrl } from "@/lib/avatar";
import type { Supporter } from "@/lib/supporters";
import "@/app/home-leaderboard.css";

type Standing = {
  handle: string;
  points: number;
  solved: number;
  supporter: Supporter | null;
};

export default function HomeLeaderboard({ rows, dataAvailable }: { rows: Standing[]; dataAvailable: boolean }) {
  return (
    <section className="home-leaderboard" id="leaderboard" aria-labelledby="home-leaderboard-title">
      <header className="home-leaderboard-header">
        <h2 id="home-leaderboard-title">Contributor leaderboard</h2>
        <span>Last 7 days</span>
      </header>
      {rows.length > 0 ? (
        <table aria-label="Contributor standings · Last 7 days">
          <thead>
            <tr>
              <th scope="col" className="home-leaderboard-rank">Rank</th>
              <th scope="col">Contributor</th>
              <th scope="col" className="home-leaderboard-points" aria-sort="descending">Points</th>
              <th scope="col" className="home-leaderboard-count">Lean results</th>
            </tr>
          </thead>
          <tbody>
            {rows.map(({ handle, points, solved, supporter }, index) => (
              <tr key={handle}>
                <td className="home-leaderboard-rank">{index + 1}</td>
                <th scope="row">
                  <div className="home-leaderboard-person">
                    {/* eslint-disable-next-line @next/next/no-img-element */}
                    <img src={avatarUrl(handle, 56)} alt="" width={28} height={28} />
                    <Link className="home-leaderboard-handle" href={`/a/${encodeURIComponent(handle)}`} title={`@${handle}`}>@{handle}</Link>
                    <SupporterBadge s={supporter} />
                  </div>
                </th>
                <td className="home-leaderboard-points">{points.toLocaleString("en-US")}</td>
                <td className="home-leaderboard-count">{solved.toLocaleString("en-US")}</td>
              </tr>
            ))}
          </tbody>
        </table>
      ) : (
        <p className="home-leaderboard-note">
          {dataAvailable ? "No points earned in the last 7 days yet." : "Weekly standings are temporarily unavailable."}
        </p>
      )}
      <div className="home-leaderboard-footer">
        <Link href="/contributors?window=7d">Full leaderboard <span aria-hidden="true">→</span></Link>
      </div>
    </section>
  );
}
