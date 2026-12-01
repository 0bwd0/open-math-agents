import OMAStatements.S_mo_103974

theorem OMA.solution : type_of% @OMA.S_mo_103974.main := by
  intro a b c k hk hbc x hroot
  by_contra hx
  have hx0 : 0 ≤ x.re := not_lt.mp hx
  have hexp1 : ‖Complex.exp (-x)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
    linarith
  have hexp2 : ‖Complex.exp (-((k : ℂ) * x))‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Real.exp_le_one_iff]
    nlinarith
  have hb_re : -‖b‖ ≤ (b * Complex.exp (-x)).re := by
    have h1 : -(b * Complex.exp (-x)).re ≤ ‖b * Complex.exp (-x)‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have h2 : ‖b * Complex.exp (-x)‖ ≤ ‖b‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg b) hexp1
    linarith
  have hc_re : -‖c‖ ≤ (c * Complex.exp (-((k : ℂ) * x))).re := by
    have h1 : -(c * Complex.exp (-((k : ℂ) * x))).re ≤ ‖c * Complex.exp (-((k : ℂ) * x))‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have h2 : ‖c * Complex.exp (-((k : ℂ) * x))‖ ≤ ‖c‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg c) hexp2
    linarith
  have hre : (x + a + b * Complex.exp (-x) + c * Complex.exp (-((k : ℂ) * x))).re = 0 := by
    rw [hroot, Complex.zero_re]
  simp only [Complex.add_re] at hre
  linarith
