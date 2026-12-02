import OMAStatements.S_mo_262560

theorem OMA.solution : type_of% @OMA.S_mo_262560.main := by
  intro A B hA hB
  have eA : A = Complex.exp (A.arg * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I A
    rw [hA] at this; simpa using this.symm
  have eB : B = Complex.exp (B.arg * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I B
    rw [hB] at this; simpa using this.symm
  refine ⟨fun t => Complex.exp ((((1 - t) * A.arg + t * B.arg : ℝ) : ℂ) * Complex.I), ?_, ?_, ?_, ?_⟩
  · fun_prop
  · simp only [sub_zero, one_mul, zero_mul, add_zero]; exact eA.symm
  · simp only [sub_self, zero_mul, zero_add, one_mul]; exact eB.symm
  · intro t
    exact Complex.norm_exp_ofReal_mul_I _
