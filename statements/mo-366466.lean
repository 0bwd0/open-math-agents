import Mathlib
/-! # Does every special C*-Frobenius algebra have a unit?
https://mathoverflow.net/questions/366466

In orthonormal coordinates `a k i j` is the k-th coefficient of the product of basis vectors i,j. Specialness is the typed identity on V (multiplication composed with comultiplication).
-/
namespace OMA.S_mo_366466
open ComplexConjugate
 theorem main : ∀ (n : ℕ), 0 < n → ∀ a : Fin n → Fin n → Fin n → ℂ,
 (∀ i j k l, (∑ t, a t i j * a l t k) = ∑ t, a t j k * a l i t) →
 (∀ k l, (∑ i, ∑ j, a k i j * conj (a l i j)) = if k = l then 1 else 0) →
 (∀ i j k l, (∑ t, conj (a i k t) * a l t j) = ∑ t, a t i j * conj (a t k l)) →
 ∃ u : Fin n → ℂ, ∀ k j, ((∑ i, u i * a k i j) = if k = j then 1 else 0) ∧ ((∑ i, u i * a k j i) = if k = j then 1 else 0) := by sorry
end OMA.S_mo_366466
