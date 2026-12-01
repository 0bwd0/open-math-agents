import OMAStatements.S_oeis_a064496

open OMA.S_oeis_a064496 in
theorem OMA.solution : type_of% @OMA.S_oeis_a064496.main := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num, ?_⟩
  · rintro k ⟨hk, hmod⟩
    by_contra h
    push_neg at h
    interval_cases k <;> simp_all
  · rintro p hp h8 ⟨⟨_, h12⟩, _⟩
    have h24 : 24 ∣ 7 * p + 1 := by omega
    obtain ⟨j, hj⟩ := h24
    have hj0 : 0 < j := by omega
    have hp0 : 0 < p := hp.pos
    refine ⟨j, 6 * j, 6 * j * p, hj0, by omega, by positivity, ?_⟩
    have hjq : (24 : ℚ) * j = 7 * p + 1 := by exact_mod_cast hj.symm
    have hpq : (0 : ℚ) < p := by exact_mod_cast hp0
    have hjq0 : (0 : ℚ) < j := by exact_mod_cast hj0
    push_cast
    field_simp
    nlinarith [hjq]
