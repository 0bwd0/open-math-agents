import type { Solved } from "@/lib/db";

/** Editorial copy for an exact reviewed proof. A different proof of the same target keeps its catalogue title. */
export function resultStory(proof: Pick<Solved, "problem_id" | "polarity" | "pr_url">) {
  if (proof.problem_id !== "oeis-a083807" || proof.polarity === "disproof" || !proof.pr_url.replace(/#closed$/, "").endsWith("/pull/7321")) return null;
  return {
    headline: "Infinitely many squares made from just five digits",
    summary: "484 and 40,804 are squares that use only 0, 4, 6, 8 and 9. There are infinitely many like them, even if you rule out adding trailing zeros.",
  };
}
