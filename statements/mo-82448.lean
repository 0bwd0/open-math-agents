import Mathlib
/-! # Birational parameterization
https://mathoverflow.net/questions/82448
The second map satisfies the surface equation but is not injective on any nonempty principal open in its domain (hence cannot be birational). -/
namespace OMA.S_mo_82448
open MvPolynomial
noncomputable def param (s t : ℂ) : ℂ × ℂ × ℂ := (s*(-1+4*t^2)/(3*t), 2*(-1+t^2)/(3*s*t), 2*s*(-1+t^2)/(3*t))
theorem main : (∀ s t : ℂ, s ≠ 0 → t ≠ 0 → let (x,y,z) := param s t; 2*x^2*y-2*z-5*x*y*z+2*y*z^2 = 0) ∧
  ∀ p : MvPolynomial (Fin 2) ℂ, p ≠ 0 → ∃ s t u v : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ eval ![s,t] p ≠ 0 ∧ eval ![u,v] p ≠ 0 ∧ (s,t) ≠ (u,v) ∧ param s t = param u v := by sorry
end OMA.S_mo_82448
