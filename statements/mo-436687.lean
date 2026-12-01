import Mathlib
/-! # How to decompose a matrix over a polynomial ring as a product of two matrices

The proposed simultaneous bounds, under the additional restrictions on the input.
https://mathoverflow.net/questions/436687
-/
namespace OMA.S_mo_436687
open MvPolynomial
theorem main : ∀ (F : Type) [Field F] (k n : ℕ), 0 < k → k < n →
  ∀ C : Matrix (Fin n) (Fin 1) (MvPolynomial (Fin k) F),
  (∀ i x, degreeOf x (C i 0) < n) →
  ∃ m ≤ k, ∃ (A : Matrix (Fin n) (Fin m) (MvPolynomial (Fin k) F))
    (B : Matrix (Fin m) (Fin 1) (MvPolynomial (Fin k) F)),
    A * B = C ∧ ∀ i j, (A i j).totalDegree ≤ 1 := by sorry
end OMA.S_mo_436687
