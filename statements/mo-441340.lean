import Mathlib
/-! # When is a prime considered to be ramified, split or inert in a non-maximal order of an imaginary quadratic number field?
https://mathoverflow.net/questions/441340
-/
namespace OMA.S_mo_441340
/-- Start with an integral basis 1,w of a quadratic order with w²=a+bw; pass to the proper suborder with basis 1,fw. Its mod-p fiber has these structure constants. -/
abbrev Fiber (a b f : ℤ) (p : ℕ) := QuadraticAlgebra (ZMod p) (↑(f^2*a) : ZMod p) (↑(f*b) : ZMod p)
/-- Proposed discriminant and radicand tests. Ramification here means a nonreduced fiber (not necessarily an ideal square). The discriminant equation puts the order in Q(√(-d)). -/
theorem main : ∀ (a b f d s : ℤ), 1 < f → 0 < d → Squarefree d → s ≠ 0 → b^2+4*a = -d*s^2 → ∀ (p : ℕ) [Fact p.Prime],
  (¬ IsReduced (Fiber a b f p) ↔ (p : ℤ) ∣ f^2*(b^2+4*a)) ∧
  (p ≠ 2 → ((legendreSym p (-d) = 1 → Nonempty (Fiber a b f p ≃+* ZMod p × ZMod p)) ∧ (legendreSym p (-d) = -1 → IsField (Fiber a b f p)))) := by sorry
end OMA.S_mo_441340
