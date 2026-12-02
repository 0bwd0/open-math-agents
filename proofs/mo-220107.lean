import OMAStatements.S_mo_220107

theorem OMA.solution : type_of% @OMA.S_mo_220107.main := by
  intro A B C D h₁ h₂
  let z := Complex.exp ((Real.log 2 : ℂ)*Complex.I)
  have hz : z ≠ 1 := by
    intro he
    have hi := congrArg Complex.im he
    have hs : 0 < Real.sin (Real.log 2) :=
      Real.sin_pos_of_pos_of_lt_pi (Real.log_pos (by norm_num)) (by linarith [Real.log_two_lt_d9,Real.pi_gt_three])
    simp only [z, Complex.exp_ofReal_mul_I_im, Complex.one_im] at hi
    linarith
  change A+B*z = C+D*z at h₂
  have hprod : (B-D)*(z-1) = 0 := by linear_combination h₂ - h₁
  have hBD := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hz))
  exact ⟨by simpa [hBD] using h₁,hBD⟩
