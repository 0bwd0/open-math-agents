import OMAStatements.S_mo_370883
import Mathlib

open Polynomial

private def matA : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 0, -1]]

private def matB : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]]

private def linMap : (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun v := v 0 • matA + v 1 • matB
  map_add' u v := by
    ext i j
    simp [add_smul]
    ring
  map_smul' c v := by
    ext i j
    simp [mul_smul]
    ring

private lemma linMap_injective : Function.Injective linMap := by
  intro u v huv
  have h0 : (linMap u) 0 0 = (linMap v) 0 0 := congrArg (fun M => M 0 0) huv
  have h1 : (linMap u) 0 1 = (linMap v) 0 1 := congrArg (fun M => M 0 1) huv
  simp [linMap, matA, matB, Matrix.add_apply, Matrix.smul_apply] at h0 h1
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma linMap_charpoly (a b : ℝ) :
    (a • matA + b • matB).charpoly = X ^ 3 - C (a ^ 2 + 2 * b ^ 2) * X := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, matA, matB,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
    ↓reduceIte, Fin.isValue, Fin.reduceEq, C_0, C_1, C_neg, C_add, C_mul, C_pow, C_ofNat]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_370883.main := by
  refine ⟨LinearMap.range linMap, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj linMap_injective, Module.finrank_fin_fun]
  · rintro _ ⟨v, rfl⟩
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [linMap, matA, matB]
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, linMap, matA, matB]
  · rintro _ ⟨v, rfl⟩ hvne
    have hpos : 0 < v 0 ^ 2 + 2 * v 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : v 0 = 0 := by nlinarith
      have h1 : v 1 = 0 := by nlinarith
      apply hvne
      have hv0 : v = 0 := by
        ext i
        fin_cases i
        · exact h0
        · exact h1
      rw [hv0, map_zero]
    let r : ℝ := Real.sqrt (v 0 ^ 2 + 2 * v 1 ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    have hr2 : r ^ 2 = v 0 ^ 2 + 2 * v 1 ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨-r, 0, r, by linarith, hr, ?_⟩
    change (v 0 • matA + v 1 • matB).charpoly = (X - C (-r)) * (X - C 0) * (X - C r)
    rw [linMap_charpoly, ← hr2]
    simp only [C_neg, C_0, C_pow]
    ring
