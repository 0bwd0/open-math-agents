import Mathlib

namespace OMA.S_mo_129285

/-- For primitive elements a,b of an enveloping algebra, expanding their
coproducts and using S(a)=−a, S(b)=−b makes the proposed Hopf expression
sum to the associative commutator ab−ba. This verifies the primitive-input
case; it does not establish equality of the generated Hopf subalgebras.

Source: https://mathoverflow.net/questions/129285
Formalization: The four coproduct terms are written explicitly in an
arbitrary associative ring. -/
theorem main : ∀ (R : Type) [Ring R] (a b : R),
    a*b + a*(-b) + b*(-a) + (-a)*(-b) = a*b-b*a := by
  sorry

end OMA.S_mo_129285