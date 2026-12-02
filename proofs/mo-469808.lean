import OMAStatements.S_mo_469808
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_469808.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [one_div] using Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  · rw [Real.arctan_add] <;> norm_num
  · simpa [one_div] using Real.two_mul_arctan_inv_2_sub_arctan_inv_7
  · simpa [one_div] using Real.two_mul_arctan_inv_3_add_arctan_inv_7
  · rw [Real.arctan_add, Real.arctan_add] <;> norm_num
