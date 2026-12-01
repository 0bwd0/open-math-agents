import Mathlib

/-!
Source: https://mathoverflow.net/questions/379086
Formalization: AI-generated with Codex, submitted by @Genbox.

For n≥3 and 0≤k≤n, the unnormalized one-roll expected gain is
2∑_{i=0}^k i−∑_{i=0}^n i, while the unnormalized expected change in t is
∑_{i=0}^n i−∑_{i=0}^k i−n. We show that strictly negative drift of t
forces strictly positive one-roll expected gain. The stopping time and
expected total gain are not constructed.
-/
namespace OMA.S_mo_379086

theorem main : ∀ (n k : ℕ) (hn : 3 ≤ n) (hk : k ≤ n) (hd : (∑ i ∈ Finset.range (n+1), (i : ℝ)) - (∑ i ∈ Finset.range (k+1), (i : ℝ)) - n < 0),
    0 < 2*(∑ i ∈ Finset.range (k+1), (i : ℝ)) -
      (∑ i ∈ Finset.range (n+1), (i : ℝ)) := by
  sorry

end OMA.S_mo_379086
