import OMAStatements.S_mo_275026

theorem OMA.solution : type_of% @OMA.S_mo_275026.main := by
  simp_rw [integral_id]
  exact ⟨fun u _ _ => by nlinarith [sq_nonneg (u - 1 / 3)], by norm_num⟩
