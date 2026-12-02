import OMAStatements.S_mo_76592

theorem OMA.solution : type_of% @OMA.S_mo_76592.main := by
  intro α _ S θ
  have h1 : ‖∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1)‖ ≤ ∑ i ∈ S, |θ i| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ i)
    simpa [Real.norm_eq_abs] using this
  have h2 : (S.card : ℂ) = (∑ i ∈ S, Complex.exp (Complex.I * θ i)) -
      ∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1) := by
    rw [Finset.sum_sub_distrib]; simp
  have h3 : ‖(S.card : ℂ)‖ ≤ ‖∑ i ∈ S, Complex.exp (Complex.I * θ i)‖ +
      ‖∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1)‖ := by
    rw [h2]; exact norm_sub_le _ _
  rw [Complex.norm_natCast] at h3
  linarith
