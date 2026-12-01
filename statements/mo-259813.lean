import Mathlib

/-! # Formula or estimates for Tr(AB)/Tr(A)
https://mathoverflow.net/questions/259813

In an orthonormal eigenbasis of B, the squared column lengths of the transformed Cholesky factor of A give unnormalized spectral weights.
-/
namespace OMA.S_mo_259813
open Matrix
open scoped BigOperators

theorem main : ∀ (n : ℕ) (_ : 0 < n) (A B C : Matrix (Fin n) (Fin n) ℝ),
    A.PosDef → B.PosDef → (∀ i j, 0 ≤ A i j) → (∀ i j, 0 ≤ B i j) →
    A = C.transpose * C →
    ∀ (U : Matrix (Fin n) (Fin n) ℝ) (η : Fin n → ℝ),
    U.transpose * U = 1 → U * U.transpose = 1 → B = U * diagonal η * U.transpose →
    let w := fun j => ∑ i, ((C * U) i j)^2 / A.trace
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      (A * B).trace / A.trace = ∑ j, w j * η j := by sorry
end OMA.S_mo_259813
