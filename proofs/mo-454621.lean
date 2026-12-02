import OMAStatements.S_mo_454621

theorem OMA.solution : type_of% @OMA.S_mo_454621.main := by
  intro t
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : Real.sqrt 2 < 2 := by nlinarith
  have ht : t = Real.sqrt 2 - 1 := rfl
  refine ⟨by rw [ht]; linarith, by rw [ht]; linarith, ?_, by rw [ht]; ring⟩
  rw [ht]
  have hpos : (0 : ℝ) < 2 + (Real.sqrt 2 - 1) := by linarith
  field_simp
  nlinarith
