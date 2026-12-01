import OMAStatements.S_mo_243756

open Matrix OMA.S_mo_243756

theorem OMA.solution : type_of% @OMA.S_mo_243756.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x y h
    have hs : 0 < x^2 + y^2 := by
      rcases h with hx | hy
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)
    simp [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    constructor
    · nlinarith [sq_nonneg x, sq_nonneg y]
    · nlinarith [sq_nonneg (x-y)]
  · norm_num [A, B, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
