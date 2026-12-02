import Mathlib

/-!
# An n x n matrix A is similar to its transpose A^T

Source: https://mathoverflow.net/questions/122345
Credit: @thechendev-tech

Every n x n matrix A over a field F is similar to its transpose A^T:
there exists an invertible matrix P over F such that A = P * A^T * P^-1.
-/

namespace OMA.S_mo_122345

theorem main :
    ∀ (F : Type) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
      ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P ∧ A = P * A.transpose * P⁻¹ := by
  sorry

end OMA.S_mo_122345
