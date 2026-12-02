import OMAStatements.S_mo_52355

theorem OMA.solution : type_of% @OMA.S_mo_52355.main := by
  intro q h0 h1 h2
  unfold OMA.S_mo_52355.qint
  have hq2 : q ^ 2 ≠ 1 := by
    intro h
    have : (q - 1) * (q + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h1 (by linarith)
    · exact h2 (by linarith)
  have hA : q - q⁻¹ ≠ 0 := by
    intro h; apply hq2; field_simp at h; nlinarith [h]
  have hB : q ^ 4 - q ^ 2 + 1 ≠ 0 := by nlinarith [sq_nonneg (q ^ 2 - 1)]
  have hC : q ^ 12 ≠ 1 := by
    intro h
    have hp : 0 < q ^ 2 := by positivity
    have : (q ^ 2) ^ 6 = 1 := by rw [← pow_mul]; simpa using h
    have := (pow_eq_one_iff_of_nonneg hp.le (by norm_num)).mp this
    exact hq2 this
  have hD : q ^ 6 - (q ^ 6)⁻¹ ≠ 0 := by
    intro h; apply hC; field_simp at h
    have : q ^ 12 = (q ^ 6) ^ 2 := by ring
    rw [this]; nlinarith [h]
  rw [div_eq_div_iff (by
    rw [div_ne_zero_iff]; exact ⟨hD, hA⟩) (by nlinarith [sq_nonneg (q ^ 2 - 1)])]
  field_simp
  ring
