import OMAStatements.S_mo_233344

open Matrix Polynomial in
open OMA.S_mo_233344 in
theorem OMA.solution : type_of% @OMA.S_mo_233344.main := by
  intro n M d _ hdet
  set A := M + diagonal d with hA
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)
  have key : A.map C + (X : ℝ[X]) • M.map C = A.map C * (1 + (X : ℝ[X]) • (A⁻¹ * M).map C) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.mul_assoc, hAinv,
      Matrix.one_mul]
  have hdC : (A.map C).det = C A.det := (RingHom.map_det C A).symm
  rw [key, Matrix.det_mul, hdC, Polynomial.coeff_C_mul, coeff_det_one_add_X_smul_one,
    Matrix.trace_mul_comm]
  field_simp
