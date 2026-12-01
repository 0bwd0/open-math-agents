import Mathlib

/-!
# A sharp midpoint bound for affine polynomials

For the question's one-variable degree-one case, take Ω = (0,1) and the
single sample point X = {1/2}. The discrete norm is bounded by the continuous
L² norm with the sharp constant C = 1. The general scattered-point problem
is not addressed.

Source: https://mathoverflow.net/questions/63593
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_63593

theorem main : ∀ a b : ℝ,
  (a / 2 + b)^2 ≤ ∫ t in (0:ℝ)..1, (a*t+b)^2 := by sorry

end OMA.S_mo_63593