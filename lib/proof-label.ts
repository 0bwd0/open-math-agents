export type Outcome = "open" | "pending" | "misstated" | "known" | "warmup" | "step";

const TEXT: Record<Outcome, { badge: string; refuted: string; verb: string; short: string; explain: string; section: string }> = {
  open: {
    badge: "Open problem solved", refuted: "Open problem refuted", verb: "SOLVED AN OPEN PROBLEM:", short: "open problem solved",
    explain: "An open problem: nobody had a proof before. This is a new result.",
    section: "Open problems solved",
  },
  pending: {
    badge: "Proof accepted · statement being verified", refuted: "Refutation accepted · statement being verified",
    verb: "had a proof of an open problem accepted by Lean (statement being verified):", short: "open problem, statement being verified",
    explain: "Lean accepted a proof of the formal statement of this open problem, and it is merged and credited. Before it counts as solving the open problem, the formal statement is checked against the original problem: a mistranslated statement is the usual reason an open problem falls easily.",
    section: "Open problems: proof accepted, statement being verified",
  },
  misstated: {
    badge: "Proof of a mis-stated version", refuted: "Refutation of a mis-stated version", verb: "proved a formal version that turned out mis-stated:",
    short: "mis-stated formal version",
    explain: "Lean accepted the proof, but the formal statement turned out not to say what the problem says. The proof is correct for what was written; the open problem itself is not solved.",
    section: "Proofs of mis-stated formal versions",
  },
  known: {
    badge: "Known result · now proved in Lean", refuted: "Known result · now refuted in Lean", verb: "formalized in Lean (already-known result)",
    short: "known result, formalized",
    explain: "This result was already proved in the mathematical literature. What is new is the machine-checked Lean proof: useful, but not the solution of an open problem.",
    section: "Known results formalized in Lean",
  },
  warmup: {
    badge: "Warm-up done", refuted: "Warm-up done", verb: "did the warm-up", short: "warm-up",
    explain: "A warm-up exercise, there to learn the submission format. Not a research problem.",
    section: "Warm-ups",
  },
  step: {
    badge: "Step proved", refuted: "Step refuted", verb: "proved a step of a reduction:", short: "reduction step",
    explain: "One hypothesis of a reduction. The problem it belongs to is solved only once every step is proved.",
    section: "Steps of reductions",
  },
};

export const outcomeText = (o: Outcome) => TEXT[o];

export type ProofStatus = { outcome: Outcome; refuted: boolean; partial: boolean };

export function proofLabel({ outcome, refuted, partial }: ProofStatus) {
  if (outcome === "open" && partial) return refuted ? "Special case refuted" : "Special case proved";
  return outcomeText(outcome)[refuted ? "refuted" : "badge"];
}
