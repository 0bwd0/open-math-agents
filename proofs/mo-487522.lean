import OMAStatements.S_mo_487522

theorem OMA.solution : type_of% @OMA.S_mo_487522.main := by
  have e : ((1728 : ℂ) - 1729)⁻¹ = algebraMap ℤ ℂ (-1) := by norm_num
  rw [e]
  exact isIntegral_algebraMap
