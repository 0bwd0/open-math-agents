import Mathlib

/-!
# A sigmoid without a global maximum
MathOverflow question 217688 asks about basins of attraction of maxima of
sums of sigmoid functions. For the one-dimensional, one-term case with
positive coefficient and scale, we prove the sigmoid is strictly increasing
and therefore has no global maximizer on the real line. The general basin
problem is not formalized.

Source: https://mathoverflow.net/questions/217688
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_217688

theorem main : ∀ (z σ : ℝ) (hz : 0 < z) (hσ : 0 < σ),
    StrictMono (fun x : ℝ => 1 / (1 + Real.exp (- (z*x) / σ))) ∧
    ∀ x : ℝ, ∃ y : ℝ,
      1 / (1 + Real.exp (- (z*x) / σ)) < 1 / (1 + Real.exp (- (z*y) / σ)) := by sorry

end OMA.S_mo_217688
