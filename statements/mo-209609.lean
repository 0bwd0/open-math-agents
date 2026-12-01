import Mathlib

/-!
# Linear solution family for a Michaelis–Menten ODE
MathOverflow question 209609 asks for facts about x′ = A₀+A₁x+A₂y+B y/x.
We construct a three-parameter family of nonconstant solutions x(y)=k y on
both half-lines, with k ≠ 0, A₂ = −A₁k and B = k(k−A₀). This is a partial
answer and does not claim a general solution for arbitrary coefficients.

Source: https://mathoverflow.net/questions/209609
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_209609

theorem main : ∀ k a b y : ℝ, k ≠ 0 → y ≠ 0 →
    HasDerivAt (fun t : ℝ => k*t) k y ∧
    deriv (fun t : ℝ => k*t) y = a+b*(k*y)+(-b*k)*y+(k*(k-a))*y/(k*y) := by sorry

end OMA.S_mo_209609