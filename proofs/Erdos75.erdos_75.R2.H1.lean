import OMAReductions.R_Erdos75_erdos_75_R2

theorem OMA.solution : OMA.R_Erdos75_erdos_75_R2.H1 := by
  rintro ⟨V, G, hchrom, hcard, hint⟩
  refine ⟨V, G, hchrom, hcard, fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, Nat.cast_zero] at hm
    have : 0 < 1 / ε := div_pos one_pos hε
    linarith
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hinv_lt : (1 : ℝ) / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hm_real_pos]
    have h1 : 1 < ε * (m : ℝ) := by
      have := (div_lt_iff₀ hε).mp hm
      linarith
    linarith
  filter_upwards [hint m hm_pos, Filter.eventually_ge_atTop 1] with n hn hn1 H hH
  obtain ⟨I, hIsub, hIind, hIpow⟩ := hn H hH
  refine ⟨I, hIsub, hIind, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hIpow_r : (n : ℝ) ^ (m - 1) < (I.card : ℝ) ^ m := by exact_mod_cast hIpow
  have h1 : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 - (1 : ℝ) / (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have h2 : ((n : ℝ) ^ (1 - (1 : ℝ) / (m : ℝ))) ^ m = (n : ℝ) ^ (m - 1) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - (1 : ℝ) / (m : ℝ))) m,
      ← Real.rpow_mul hn_pos.le]
    have hexp : (1 - (1 : ℝ) / (m : ℝ)) * (m : ℝ) = ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      field_simp [hm_real_pos.ne']
    rw [hexp, Real.rpow_natCast]
  have hlt_pow : ((n : ℝ) ^ (1 - (1 : ℝ) / (m : ℝ))) ^ m < (I.card : ℝ) ^ m := by
    rw [h2]; exact hIpow_r
  have hlt : (n : ℝ) ^ (1 - (1 : ℝ) / (m : ℝ)) < (I.card : ℝ) := by
    by_contra hge
    push_neg at hge
    have hnn : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
    have hpow_le : (I.card : ℝ) ^ m ≤ ((n : ℝ) ^ (1 - (1 : ℝ) / (m : ℝ))) ^ m :=
      pow_le_pow_left₀ hnn hge m
    linarith
  exact lt_of_le_of_lt h1 hlt
