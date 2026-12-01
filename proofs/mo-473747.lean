import OMAStatements.S_mo_473747
import Mathlib

open OMA.S_mo_473747

private theorem dot_coord {n : ℕ} (i : Fin n) (v : Fin n → ℝ) :
    dot (Pi.single i 1) v = algebraMap ℝ _ (v i) := by
  have h : QuadraticMap.polar (Q n) (Pi.single i 1) v = 2 * v i := by
    simp only [QuadraticMap.polar, Q, QuadraticMap.weightedSumSquares_apply, one_smul,
      Pi.add_apply, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ j, ((Pi.single i 1 : Fin n → ℝ) j * (2 * v j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by simp [Pi.single_apply, ite_mul]
  rw [dot, CliffordAlgebra.ι_mul_ι_add_swap, h, Algebra.smul_def, ← map_mul]
  congr 1
  ring

theorem OMA.solution : type_of% @OMA.S_mo_473747.main := by
  intro n hn A x
  let L := LinearMap.toContinuousLinearMap (Matrix.toLin' A)
  have hd (v : Fin n → ℝ) : lineDeriv ℝ A.mulVec x v = A.mulVec v :=
    (L.hasFDerivAt.hasLineDerivAt v).lineDeriv
  simp only [hd, dot_coord, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.trace,
    Matrix.diag_apply, map_sum]
