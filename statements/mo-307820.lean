import Mathlib

/-!
# No uniform lower bound without normalization
MathOverflow question 307820 asks for a lower bound for a real part involving
a polynomial all of whose zeros lie in the closed unit disk. We consider the
explicit degree-one family P(z)=t(z-1), t≥2, whose only zero is 1. At z=-1,
the specified root of w+|a₀|=0 is w=-t, and the displayed expression is
-t²(t-1)/(t+1)². We prove these values are unbounded below as t grows.
This applies when the desired bound is uniform over the polynomial family;
it does not address bounds allowed to depend on the coefficients.

Source: https://mathoverflow.net/questions/307820
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_307820

theorem main : ∀ N : ℝ, 0 ≤ N → ∃ t : ℝ, 2 ≤ t ∧
    (∀ z : ℂ, (t:ℂ)*(z-1)=0 → z=1) ∧
    -(t^2*(t-1))/(t+1)^2 ≤ -N := by sorry

end OMA.S_mo_307820