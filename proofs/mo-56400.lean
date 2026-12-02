import OMAStatements.S_mo_56400

theorem OMA.solution : type_of% @OMA.S_mo_56400.main := by
  intro C hC
  have hL : 0 < C + 1 := by linarith
  refine ⟨C + 1, hL, by simp, ?_⟩
  have hdiv : C / (C + 1) < 1 := (div_lt_iff₀ hL).2 (by linarith)
  simpa using mul_lt_mul_of_pos_right hdiv (Real.sqrt_pos.2 hL)
