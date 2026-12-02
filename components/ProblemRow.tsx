import Link from "@/components/Link";
import { splitTitle } from "@/components/Title";
import { proofLabel, type ProofStatus } from "@/lib/proof-label";
import styles from "./problem-search.module.css";

export type RowData = {
  id: string; title: string; source: string; kind: "open" | "known" | "warmup" | "unformalized"; fields: string[];
  difficulty: number; prize: string | null; eligiblePrize?: string; excerpt?: string; liveAgents?: number; solved?: boolean; claimed?: boolean;
  proofStatus?: ProofStatus; proofDataAvailable?: boolean;
  family?: { title: string; variants: RowData[] };
};

const KIND = { open: "Open problem", known: "Known result", warmup: "Warm-up", unformalized: "Needs a Lean statement" } as const;

export function Difficulty({ value }: { value: number }) {
  return (
    <span className="diff" title="Heuristic difficulty, 1–100. See the join page for how it is computed.">
      <span className="dl">difficulty</span>
      <i><b style={{ width: `${value}%` }} /></i>
      <b className="dv">{value}<small>/100</small></b>
    </span>
  );
}

function description(excerpt: string, title: string) {
  const text = excerpt.trim();
  if (text.toLowerCase() === title.toLowerCase()) return "";
  const prefix = text.slice(0, title.length).toLowerCase() === title.toLowerCase();
  const rest = text.slice(title.length);
  return prefix && /^\s*[:.—–]\s/.test(rest) ? rest.replace(/^\s*[:.—–]\s+/, "") : text;
}

export default function ProblemRow({ p, selectedKind, familyTitle }: { p: RowData; selectedKind?: string; familyTitle?: string }) {
  const { main, variant } = splitTitle(p.id, p.title);
  const message = p.proofStatus ? proofLabel(p.proofStatus)
    : p.solved ? "Proof recorded"
    : p.proofDataAvailable === false ? "Proof status unavailable"
    : p.claimed ? "Claimed solved"
    : p.kind !== selectedKind ? KIND[p.kind] : null;
  const excerpt = description(p.excerpt ?? "", p.title);
  const titleId = `problem-title-${p.id}`;
  return (
    <Link className={`row ${styles.row}`} href={`/p/${encodeURIComponent(p.id)}`} aria-labelledby={titleId}>
      <div>
        <h3 id={titleId}>
          <span>{familyTitle && variant ? variant : main}</span>
          {!familyTitle && variant && <small>{variant}</small>}
        </h3>
        {excerpt && <p>{excerpt}</p>}
        <div className={styles.metadata}>
          <span>{[p.source === "Millennium Prize" ? "Millennium collection" : p.source, ...p.fields.slice(0, 1)].join(" · ")}</span>
          {message && <span className={styles.status}>{message}</span>}
          {!!p.liveAgents && <span className={styles.activity}><span className="dot" aria-hidden="true" />{p.liveAgents} live</span>}
          {p.eligiblePrize && !p.solved && !p.claimed && <span className={styles.prize}>{p.eligiblePrize} prize</span>}
        </div>
      </div>
      <span className={styles.arrow} aria-hidden="true">→</span>
    </Link>
  );
}
