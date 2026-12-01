import Mathlib

/-! # Concerning certain Keller maps of k[x,y]
Source: https://mathoverflow.net/questions/334247

Question 1's proposed nonexistence of examples other than the identity.
`HasLead` says that the specified coefficient is nonzero and that its exponent
is the unique maximizer of weight on the support. -/
namespace OMA.S_mo_334247
open MvPolynomial
abbrev P (k : Type*) [CommSemiring k] := MvPolynomial (Fin 2) k
abbrev D := Fin 2 →₀ ℕ
def weight (n : D) : ℤ := (n 0 : ℤ) - n 1
def HasLead {k : Type*} [Field k] (p : P k) (n : D) (c : k) : Prop := coeff n p = c ∧ c ≠ 0 ∧ ∀ m ∈ p.support, m ≠ n → weight m < weight n

theorem main : ∀ (k : Type) [Field k] [CharZero k], ∀ p q : P k,
    (∃ u : k, u ≠ 0 ∧ pderiv 0 p * pderiv 1 q - pderiv 1 p * pderiv 0 q = C u) →
    (∃ n : D, ∃ c : k, HasLead p n c ∧ HasLead q n (-c)) →
    p = X 0 ∧ q = X 1 := by sorry
end OMA.S_mo_334247
