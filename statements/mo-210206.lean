import Mathlib

/-!
# Determining Nullspace Basis such that only one column is deleted or added as row is added or deleted, and remaining columns of basis stay the same
[Source](https://mathoverflow.net/questions/210206)
-/

namespace OMA.S_mo_210206

/-- The columns of `Z` form a basis of the nullspace of `A`. -/
def IsNullspaceBasis {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  LinearIndependent ℝ Z.col ∧
    Submodule.span ℝ (Set.range Z.col) = LinearMap.ker A.mulVecLin

theorem main :
    (∀ (m k : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + k + 1)) ℝ)
      (Z : Matrix (Fin (m + k + 1)) (Fin k) ℝ) (i : Fin (m + 1)),
      A.rank = m + 1 →
      IsNullspaceBasis A Z →
      ∃ v : Fin (m + k + 1) → ℝ,
        IsNullspaceBasis (A.submatrix i.succAbove id)
          (Matrix.of (Fin.snoc Z.transpose v)).transpose) ∧
    (∀ (m k : ℕ) (A : Matrix (Fin m) (Fin (m + k + 2)) ℝ),
      A.rank = m →
      ¬ ∃ Z : Matrix (Fin (m + k + 2)) (Fin (k + 2)) ℝ,
        IsNullspaceBasis A Z ∧
        ∀ r : Fin (m + k + 2) → ℝ,
          (Matrix.of (Fin.snoc A r)).rank = m + 1 →
          ∃ j : Fin (k + 2),
            IsNullspaceBasis (Matrix.of (Fin.snoc A r)) (Z.submatrix id j.succAbove)) := by
  sorry

end OMA.S_mo_210206
