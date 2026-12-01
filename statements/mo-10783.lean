import Mathlib
/-! # Hyperplane descriptions over Schur-partially-ordered fields
https://mathoverflow.net/questions/10783

In one variable the Schur polynomials are the monomials. We use the fraction field of the rational polynomial ring and allow zero as a nonnegative coefficient.
-/
namespace OMA.S_mo_10783
open Polynomial
abbrev K := RatFunc ℚ
abbrev R := Polynomial ℚ
noncomputable abbrev inc := algebraMap R K
def NN (p : R) : Prop := ∀ i, 0 ≤ p.coeff i
def P (z : K) : Prop := ∃ p q : R, NN p ∧ NN q ∧ q ≠ 0 ∧ z = inc p / inc q
def cone (t x : K) : Prop := ∃ r s, P r ∧ P s ∧ x = r + s*t

theorem main : ∃ t : K, t ≠ 0 ∧ (∀ x, cone t x → cone t (-x) → x = 0) ∧
    ¬ ∃ A : Set K, ∀ x, cone t x ↔ ∀ a ∈ A, P (a*x) := by sorry
end OMA.S_mo_10783
