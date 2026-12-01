import Mathlib

namespace OMA.S_mo_20727

/-- https://mathoverflow.net/questions/20727
For any nonempty finite sample of ratings in [0,1], its empirical mean lies
in [0,1] and its empirical variance is at most mean*(1-mean). This is a
distribution-free bound, not a confidence interval.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (n : ℕ) (x : Fin n → ℝ), 0 < n →
    (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
    let m := (∑ i, x i) / n
    let q := (∑ i, (x i) ^ 2) / n
    0 ≤ m ∧ m ≤ 1 ∧ q - m ^ 2 ≤ m * (1 - m) := by
  sorry

end OMA.S_mo_20727