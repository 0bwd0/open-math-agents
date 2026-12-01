import Mathlib
/-!
Source: https://mathoverflow.net/questions/386626
Formalization: AI-generated with Codex, submitted by @Genbox.
For two radius-1/2 circles whose centers are separated by d in [0,3/2],
the corresponding quadratic system has a real solution exactly for d ≤ 1.
All coefficients of these two quadratics lie in [-1,1]. This is a special
family and does not determine the probability for random coefficients.
-/
namespace OMA.S_mo_386626
theorem main : ∀ (d : ℝ), 0 ≤ d → d ≤ 3/2 →
    ((∃ x y : ℝ, (x^2 + y^2 - 1/4)/2 = 0 ∧
      ((x-d)^2 + y^2 - 1/4)/2 = 0) ↔ d ≤ 1) := by
  sorry
end OMA.S_mo_386626