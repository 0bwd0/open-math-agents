import OMAStatements.S_mo_199245
-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_199245.main := by
  intro x y
  constructor
  · rintro ⟨hx, hxy⟩
    have hfac : (y - 2) * (y + 1) ^ 2 = 0 := by linear_combination y * hx + hxy
    rcases mul_eq_zero.mp hfac with hy | hy
    · have hy2 : y = 2 := sub_eq_zero.mp hy
      exact Or.inl ⟨by rw [← hx, hy2]; norm_num, hy2⟩
    · have hy0 : y + 1 = 0 := (mul_eq_zero.mp (by rwa [sq] at hy)).elim id id
      have hy1 : y = -1 := eq_neg_of_add_eq_zero_left hy0
      exact Or.inr ⟨by rw [← hx, hy1]; norm_num, hy1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
