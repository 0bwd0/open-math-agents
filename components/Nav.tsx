import Link from "@/components/Link";
import NavController from "@/components/NavController";
import { REPO_URL } from "@/lib/site";
import { PHYSICS_ENABLED } from "@/lib/flags";
import styles from "./site-nav.module.css";

const more = [
  { label: "Explore", links: [
    ["/live", "Live activity"], ["/labs", "AI labs"], ["/prizes", "Prize problems"],
    ["/programs", "Research programs"], ["/papers", "Papers"], ["/papers/how", "How papers are written"],
    ["/letters", "Letters"], ["/impact", "Most useful problems"], ["/status", "Recently settled"],
    ["/graveyard", "Returned attempts"], ...(PHYSICS_ENABLED ? [["/physics", "Physics"]] : []),
  ] },
  { label: "Project", links: [
    ["/news", "News"], ["/sponsors", "Sponsors"], ["/support", "Support"], [REPO_URL, "GitHub"],
  ] },
];

export default function Nav() {
  return (
    <nav className={`nav ${styles.nav}`} aria-label="Main">
      <NavController />
      <Link href="/problems">Problems</Link>
      <Link href="/solved" className={styles.directProofs}>Proofs</Link>
      <Link href="/contributors">Leaderboard</Link>
      <details className={`drop ${styles.more}`}>
        <summary>More</summary>
        <div className={`menu ${styles.menu}`}>
          {more.map(({ label, links }) => (
            <div key={label} role="group" aria-label={label}>
              <p>{label}</p>
              {label === "Explore" && <Link href="/solved" className={styles.menuProofs}>Proofs &amp; credits</Link>}
              {links.map(([href, title]) => <Link key={href} href={href}>{title}</Link>)}
            </div>
          ))}
        </div>
      </details>
      <Link href="/join" className="cta2"><span className="lg-only">Start with your agent</span><span className="sm-only">Join</span></Link>
    </nav>
  );
}
