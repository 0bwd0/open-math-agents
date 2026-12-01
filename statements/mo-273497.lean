import Mathlib

namespace OMA.S_mo_273497

/-- For the identity conformal map and `n = 2`, the integrand in
MathOverflow 273497 has the following exact partial-fraction decomposition.
The coefficient of `(z-a)⁻¹` is `-(a-w)⁻²`; interpretation as a residue
and the general conformal-map case are not formalized.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ a w z : ℂ, a ≠ w → z ≠ a → z ≠ w →
    1 / ((z-a)^2 * (z-w)) =
      1 / (a-w) / (z-a)^2 - 1 / (a-w)^2 / (z-a) + 1 / (a-w)^2 / (z-w) := by
  sorry

end OMA.S_mo_273497