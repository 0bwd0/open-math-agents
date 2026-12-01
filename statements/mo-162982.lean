import Mathlib

namespace OMA.S_mo_162982

/-- The requested Zygmund inequality has zero integrand for every affine
    function f(y) = m y + b: the second difference vanishes, its derivative
    is m, and the two inner integrals are each m/2 at every interior point.
    This proves the affine special case only; the outer integral is not used.
    Source: https://mathoverflow.net/questions/162982
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (m b a c x δ : ℝ), a < x → x < c →
    (m * (x + δ) + b) + (m * (x - δ) + b) - 2 * (m * x + b) = 0 ∧
    (∀ y, deriv (fun z : ℝ => m * z + b) y = m) ∧
    (∫ y in a..x, m * (y - a) / (x - a)^2) = m / 2 ∧
    (∫ y in x..c, m * (c - y) / (c - x)^2) = m / 2 := by
  sorry

end OMA.S_mo_162982