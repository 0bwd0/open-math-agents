import OMAStatements.S_mo_243756
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_243756.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_243756.A]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_243756.B]
  · intro x y hxy
    have h : 0 < x ^ 2 + y ^ 2 := by
      rcases hxy with h | h
      · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg y]
      · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg x]
    constructor
    · simp [OMA.S_mo_243756.A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg x, sq_nonneg y]
    · simp [OMA.S_mo_243756.B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]
  · simp [OMA.S_mo_243756.A, OMA.S_mo_243756.B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
