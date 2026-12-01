import Mathlib

/-!
# Proximal map of a nonnegative quadratic

For H = ℝ and f(h) = a h² with a ≥ 0, the objective displayed in the
question has the unique minimizer 2x/(2+a). Thus these linear contractions
provide a concrete family in the image of the proximal operator. The full
characterization requested in the question is not addressed.

Source: https://mathoverflow.net/questions/322401
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_322401

theorem main : ∀ a x : ℝ, 0 ≤ a → ∀ z : ℝ,
  let h := 2*x/(2+a)
  (x-h)^2 + (1/2)*a*h^2 ≤ (x-z)^2 + (1/2)*a*z^2 ∧
  ((x-h)^2 + (1/2)*a*h^2 = (x-z)^2 + (1/2)*a*z^2 ↔ z = h) := by sorry

end OMA.S_mo_322401