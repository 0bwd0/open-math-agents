import OMAStatements.S_mo_83084

theorem OMA.solution : type_of% @OMA.S_mo_83084.main := by
  intro a b c ha hc h
  have hp : 0 < Real.sqrt a * Real.sqrt c := mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hc)
  have hsq : (b / (Real.sqrt a * Real.sqrt c))^2 ≤ 1 := by
    rw [div_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le]
    exact (div_le_iff₀ (mul_pos ha hc)).mpr (by simpa using h)
  exact ⟨(abs_le.mpr ⟨by nlinarith,by nlinarith⟩), sub_nonneg.mpr hsq⟩
