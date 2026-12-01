import Mathlib

/-!
# An entire family of polynomial ODE solutions

For arbitrary complex a≠0 and b, the first-order polynomial ODE f'=af+b,
f(0)=0 has the explicit entire solution f(z)=(b/a)(exp(az)−1). This provides
a family of positive instances of the question; no general decision procedure
is claimed.

Source: https://mathoverflow.net/questions/21619
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_21619

noncomputable def sol (a b z : ℂ) : ℂ := (b/a)*(Complex.exp (a*z)-1)

theorem main : ∀ a b : ℂ, a ≠ 0 → sol a b 0 = 0 ∧
    ∀ z : ℂ, HasDerivAt (sol a b) (a * sol a b z + b) z := by sorry

end OMA.S_mo_21619