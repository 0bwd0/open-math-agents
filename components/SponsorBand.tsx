import Link from "@/components/Link";

/** tier sets where the logo goes: lead, sponsor and supporter logos sit in cards, backers in a plain grid below. */
export type BandSponsor = { name: string; url?: string; logo: string; tier: "backer" | "supporter" | "sponsor" | "lead"; showName?: boolean; small?: boolean; referrer?: boolean };

const CARD_TIERS = [
  ["lead", "Lead sponsors"],
  ["sponsor", "Sponsors"],
  ["supporter", "Supporters"],
] as const;

/**
 * "Made possible by": every sponsor's logo under the hero, standing still (no scrolling). Lead sponsors, sponsors and
 * supporters each get a row of cards; backers follow in a grid of plain logos. Sponsors arrive sorted (readSponsors).
 */
export default function SponsorBand({ sponsors, slot }: { sponsors: BandSponsor[]; slot: string }) {
  const logo = (s: BandSponsor) => {
    const inner = (
      <>
        {/* eslint-disable-next-line @next/next/no-img-element */}
        <img src={s.logo} alt={s.showName ? "" : s.name} className={s.small ? "t-small" : undefined} />
        {s.showName ? <span className="sname">{s.name}</span> : null}
      </>
    );
    return s.url
      ? <a key={s.name} href={s.url} target="_blank" rel={s.referrer ? "sponsored" : "noreferrer sponsored"} title={s.name}>{inner}</a>
      : <span key={s.name} title={s.name}>{inner}</span>;
  };
  const backers = sponsors.filter((s) => s.tier === "backer");

  return (
    <section className="backed" aria-label="Sponsors">
      <div className="wrap backed-in">
        <div className="backed-head">
          <h2>Made possible by</h2>
          <Link href="/sponsors#tiers" className="slot">{slot}</Link>
        </div>
        {CARD_TIERS.map(([tier, label]) => {
          const list = sponsors.filter((s) => s.tier === tier);
          return list.length ? (
            <div key={tier} className={`backed-tier backed-${tier}`}>
              <div className="k">{label}</div>
              <div className="backed-cards">{list.map(logo)}</div>
            </div>
          ) : null;
        })}
        {backers.length ? (
          <div className="backed-tier backed-backer">
            <div className="k">Backers</div>
            <div className="backed-grid">{backers.map(logo)}</div>
          </div>
        ) : null}
      </div>
    </section>
  );
}
