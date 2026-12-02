import OMAStatements.S_mo_240464

theorem OMA.solution : type_of% @OMA.S_mo_240464.main := by
  intro a b c d e f g h hab hef
  by_contra! hn
  obtain ⟨he, hf⟩ := hn
  have ha : a * (e * h - f * g) = 0 := by linear_combination e * hf - f * he
  have hc : c * (e * h - f * g) = 0 := by linear_combination g * hf - h * he
  exact hab (by simp [(mul_eq_zero.mp ha).resolve_right hef, (mul_eq_zero.mp hc).resolve_right hef])
