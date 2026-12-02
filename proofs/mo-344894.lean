import OMAStatements.S_mo_344894
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_344894.main := by
  intro R M _ _ _ n P hP hdiv T
  choose S' hS' using fun i => hdiv _ hP (T i)
  refine ⟨OMA.S_mo_344894.matVecMul P.adjugate S', ?_⟩
  funext i
  simp only [OMA.S_mo_344894.matVecMul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.mul_adjugate, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact hS' i
