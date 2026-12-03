import OMAStatements.S_arxiv_2306_02390
import Mathlib

open OMA.S_arxiv_2306_02390

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_02390.main := by
  intro F _ h2 a ha
  have h1 : xbar F a ^ 2 = 1 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [xbar, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;>
      field_simp [h2, ha]
  have h2_pow : ybar F ^ 3 = 1 := by
    rw [show ybar F ^ 3 = ybar F * ybar F * ybar F by simp [pow_succ, pow_zero]]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ybar, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;>
      field_simp [h2] <;> ring
  have hdet : (ybar F).det = 1 := by
    let π : Equiv.Perm (Fin 9) :=
      { toFun := ![2, 0, 1, 7, 3, 5, 8, 4, 6]
        invFun := ![1, 2, 0, 4, 7, 5, 8, 3, 6]
        left_inv := by decide
        right_inv := by decide }
    have hsign : (Equiv.Perm.sign π : F) = -1 := by
      have hs : Equiv.Perm.sign π = -1 := by decide
      rw [hs]; simp
    let E : Matrix (Fin 9) (Fin 9) F := Matrix.transvection 6 5 (-2)
    have hdetE : E.det = 1 := Matrix.det_transvection_of_ne 6 5 (by decide) (-2)
    let U : Matrix (Fin 9) (Fin 9) F := (E * ybar F).submatrix id π
    have htri : U.BlockTriangular id := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [U, E, π, ybar, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_succ,
          Matrix.one_apply, Matrix.single] at hij ⊢ <;>
        try omega
    have hdetU : U.det = -1 := by
      rw [Matrix.BlockTriangular.det htri, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp [U, E, π, ybar, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.one_apply, Matrix.single]
      field_simp [h2]
      ring
    have hrel : U.det = (Equiv.Perm.sign π : F) * (E * ybar F).det := by
      dsimp only [U]
      rw [Matrix.det_permute', Matrix.det_transpose]
      simp [Matrix.submatrix_id_id]
    rw [Matrix.det_mul, hdetE, one_mul, hsign, hdetU] at hrel
    linear_combination -hrel
  have hxJ : (xbar F a).transpose * J F * xbar F a = J F := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [xbar, J, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      field_simp [h2, ha]
  have hyJ : (ybar F).transpose * J F * ybar F = J F := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ybar, J, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      field_simp [h2] <;> ring
  have htr : (xbar F a * ybar F).trace = -(a + a⁻¹) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      xbar, ybar]
    simp [Fin.succ]
    field_simp [h2, ha]
    ring
  exact ⟨h1, h2_pow, hdet, hxJ, hyJ, htr⟩
