import OMAStatements.S_mo_135078

theorem OMA.solution : type_of% @OMA.S_mo_135078.main := by
  refine ⟨?_, ?_⟩
  · intro a ha T
    have h := integral_exp_mul_complex (a := 0) (b := T) ha
    simpa using h
  · intro T; simp
