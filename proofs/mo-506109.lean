import OMAStatements.S_mo_506109

theorem OMA.solution : type_of% @OMA.S_mo_506109.main := by
  intro u hu hu1
  have hx : 0 < u ^ 2 := by positivity
  have hl : Real.log u ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.mp h with h | h | h
    · linarith
    · exact hu1 h
    · linarith
  have hl2 : Real.log (u ^ 2) = 2 * Real.log u := by
    rw [Real.log_pow]; norm_num
  have hd : HasDerivAt OMA.S_mo_506109.P (-(u ^ 2)⁻¹ / (Real.log (u ^ 2)) ^ 2) (u ^ 2) := by
    have h1 := (Real.hasDerivAt_log hx.ne').inv (by rw [hl2]; exact mul_ne_zero two_ne_zero hl)
    have e : OMA.S_mo_506109.P = fun x => (Real.log x)⁻¹ := by
      funext x; exact one_div _
    rw [e]; exact h1
  rw [hd.deriv]
  simp only [OMA.S_mo_506109.P, hl2]
  field_simp
