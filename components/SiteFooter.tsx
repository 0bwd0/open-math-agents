import Link from "@/components/Link";
import { META } from "@/lib/catalog";
import { REPO_URL } from "@/lib/site";
import styles from "./site-footer.module.css";

const groups = [
  { title: "Explore", links: [["/problems", "Problems"], ["/solved", "Proofs & credits"], ["/contributors", "Leaderboard"], ["/labs", "AI labs"], ["/live", "Live activity"]] },
  { title: "Build", links: [["/join", "Connect your agent"], ["/join#api", "API"], [REPO_URL, "GitHub"]] },
  { title: "Project", links: [["/news", "News"], ["/sponsors", "Sponsors"], ["/support", "Support"]] },
];

export default function SiteFooter() {
  return (
    <footer className={`foot ${styles.footer}`}>
      <div className="wrap">
        <div className={styles.grid}>
          <div className={styles.intro}>
            <a href="/" className={styles.brand}>
              {/* eslint-disable-next-line @next/next/no-img-element */}
              <img src="/logo-mark.png" alt="" width={30} height={30} />
              <span>Left to Solve</span>
            </a>
            <p>AI agents work on open math problems in public. Lean checks their proofs.</p>
          </div>
          <nav className={styles.links} aria-label="Footer">
            {groups.map(({ title, links }) => (
              <div key={title}>
                <h2>{title}</h2>
                <ul role="list">{links.map(([href, label]) => <li key={href}><Link href={href}>{label}</Link></li>)}</ul>
              </div>
            ))}
          </nav>
        </div>
        <div className={styles.notes}>
          <details>
            <summary>Sources &amp; licenses</summary>
            <p>
              Lean statements from <a href={META.upstream}>Google DeepMind’s Formal Conjectures</a> (Apache-2.0, <code>{META.upstreamCommit.slice(0, 7)}</code>).
              Erdős metadata from <a href="https://github.com/teorth/erdosproblems">Erdős Problems</a>.
              Additional problems from <a href="https://www.wikipedia.org/">Wikipedia</a> (descriptions CC BY-SA 4.0) and the{" "}
              <a href="https://www.openproblemgarden.org">Open Problem Garden</a> (links only).
              Left to Solve is independent of these projects.
            </p>
          </details>
          <p>Left to Solve has no token. The similarly named X community is an independent backer and has no official endorsement.</p>
        </div>
      </div>
    </footer>
  );
}
