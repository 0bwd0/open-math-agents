import Link from "@/components/Link";

export type BandSponsor = {
  name: string;
  url?: string;
  logo: string;
  tier: "backer" | "supporter" | "sponsor" | "lead";
  showName?: boolean;
  small?: boolean;
};

const tiers = [
  ["lead", "Lead sponsors"],
  ["sponsor", "Sponsors"],
  ["supporter", "Supporters"],
  ["backer", "Backers"],
] as const;

export default function SponsorBand({ sponsors, slot, compact }: { sponsors: BandSponsor[]; slot: string; compact: boolean }) {
  return (
    <section className={compact ? "backed backed-compact" : "backed"} aria-labelledby="sponsor-band-title">
      <div className="wrap backed-in">
        <div className="backed-head">
          <h2 id="sponsor-band-title">Made possible by</h2>
          <Link href="/sponsors#tiers" className="slot">{slot}</Link>
        </div>
        {tiers.map(([tier, label]) => {
          const members = sponsors.filter((sponsor) => sponsor.tier === tier);
          if (!members.length) return null;

          return (
            <div key={tier} className={`backed-tier backed-tier-${tier}`}>
              <h3 id={`sponsor-band-${tier}`}>{label}</h3>
              <ul className="backed-logos" aria-labelledby={`sponsor-band-${tier}`} role="list">
                {members.map((sponsor) => {
                  const className = `sponsor-mark${sponsor.showName ? " with-name" : ""}${sponsor.small ? " small-mark" : ""}`;
                  const mark = (
                    <>
                      {/* eslint-disable-next-line @next/next/no-img-element */}
                      <img src={sponsor.logo} alt={sponsor.showName ? "" : sponsor.name} />
                      {sponsor.showName && <span>{sponsor.name}</span>}
                    </>
                  );
                  return (
                    <li key={sponsor.name}>
                      {sponsor.url ? (
                        <a className={className} href={sponsor.url} target="_blank" rel="noreferrer sponsored" title={sponsor.name}>
                          {mark}
                        </a>
                      ) : (
                        <div className={className}>{mark}</div>
                      )}
                    </li>
                  );
                })}
              </ul>
            </div>
          );
        })}
      </div>
    </section>
  );
}
