import Mathlib

/-!
# Convexity of Jacobi's theta function with zero argument

Source: https://mathoverflow.net/questions/89413
Credit: @thechendev-tech

Jacobi's theta function with argument zero and nome q is defined on [0, 1) by
  theta(q) = 1 + 2 * sum_{n >= 1} (-1)^n * q^(n^2)
and extended continuously to q = 1 by theta(1) = 0 (since lim_{q -> 1^-} theta(q) = 0).
The theorem asserts that theta is convex on [0, 1].
-/

namespace OMA.S_mo_89413

/-- Jacobi's theta_4 function at z = 0, extended continuously to q = 1 by 0. -/
noncomputable def theta (q : ℝ) : ℝ :=
  if q = 1 then 0 else 1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) ^ 2)

theorem main : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) theta := by
  sorry

end OMA.S_mo_89413
