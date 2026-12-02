import type { Badge } from "@/lib/badges";

/** A small medal: a disc on a ribbon, the tier's metal, and a glyph for the badge. */
function Medal({ b }: { b: Badge }) {
  const glyph: Record<Badge["id"], string> = { points: "★", open: "!", proofs: "✓", pioneer: "⚑", marathon: "∞", refuter: "✗", polymath: "◆", first: "1" };
  return (
    <svg viewBox="0 0 28 34" className="medal-ico" aria-hidden="true">
      <path d="M8 1h5l3 11h-5zM15 1h5l-3 11h-5z" className="ribbon" />
      <circle cx="14" cy="21" r="11" className="disc" />
      <circle cx="14" cy="21" r="8" className="ring" />
      <text x="14" y="25.5" textAnchor="middle">{glyph[b.id]}</text>
    </svg>
  );
}

export default function ProfileBadges({ badges }: { badges: Badge[] }) {
  return (
    <ul className="profile-badges">
      {badges.map((b) => (
        <li key={b.id}>
          <details className={`medal ${b.tier}`}>
            <summary>
              <Medal b={b} />
              <span className="medal-copy"><strong>{b.title}</strong><small>{b.sub}</small></span>
            </summary>
            <p>{b.why}</p>
          </details>
        </li>
      ))}
    </ul>
  );
}
