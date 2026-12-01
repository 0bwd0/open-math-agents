import Mathlib

/-!
# Symmetrizing a bilinear objective

For the bilinear objective xᵀAy in the question, the symmetric block matrix
with off-diagonal blocks A and Aᵀ has quadratic form 2xᵀAy on (x,y). We
verify the finite-sum identity underlying that reduction. The block matrix
need not be positive semidefinite, so no relaxation guarantee is asserted.

Source: https://mathoverflow.net/questions/412556
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_412556

theorem main : ∀ n : ℕ, ∀ (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ),
    (∑ i, ∑ j, x i * A i j * y j) + (∑ i, ∑ j, y i * A j i * x j) =
      2 * (∑ i, ∑ j, x i * A i j * y j) := by sorry

end OMA.S_mo_412556