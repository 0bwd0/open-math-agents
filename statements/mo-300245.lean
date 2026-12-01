import Mathlib

/-! # When D and D[x] have isomorphic t-class groups
https://mathoverflow.net/questions/300245

A counterexample in the stronger form of an isomorphism of the rings themselves:
such an isomorphism transports fractional ideals, t-products and principal ideals,
hence induces an abstract isomorphism of t-class groups. Non-normality rules out
surjectivity of the canonical extension homomorphism by Gabelli's theorem.
-/
namespace OMA.S_mo_300245

theorem main : ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D),
    ¬ IsIntegrallyClosed D ∧ Nonempty (D ≃+* Polynomial D) := by sorry

end OMA.S_mo_300245
