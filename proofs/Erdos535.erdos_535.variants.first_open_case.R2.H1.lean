import OMAReductions.R_Erdos535_erdos_535_variants_first_open_case_R2

open Filter Real

theorem OMA.solution : OMA.R_Erdos535_erdos_535_variants_first_open_case_R2.H1 := by
  rintro ⟨C, hev⟩
  refine ⟨(2 * C + 1 : ℝ), by positivity, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 16] with N hN hN16
  by_cases hf0 : Erdos535.f 3 N = 0
  · rw [hf0, Nat.cast_zero]
    positivity
  set M := Nat.log 2 (Nat.log 2 N)
  have hlog2N_ge4 : 4 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 4 ≤ N)
  have hM_ge2 : 2 ≤ M := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 2 ≤ Nat.log 2 N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hf_pos : (0 : ℝ) < (Erdos535.f 3 N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hf0
  have hf_ge1 : (1 : ℝ) ≤ (Erdos535.f 3 N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hf0
  have hlog2_lt1 : Real.log 2 < 1 := by
    have : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) this
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have h1 : Real.exp 1 < (N : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 16)) (by exact_mod_cast hN16)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h1
  have hloglog_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  have hlogN_lt : Real.log (N : ℝ) < ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
    have hpow : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have h1 : Real.log (N : ℝ) < Real.log ((2 : ℝ) ^ (Nat.log 2 N + 1)) := Real.log_lt_log hN_pos hpow
    rw [Real.log_pow] at h1
    have hpos : (0 : ℝ) < ((Nat.log 2 N + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hloglog_lt : Real.log (Real.log (N : ℝ)) < 2 * (M : ℝ) := by
    have hstep1 : Nat.log 2 N + 1 ≤ 2 ^ (M + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 N)
    have hstep1_r : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (M + 1) := by exact_mod_cast hstep1
    have hlt_pow : Real.log (N : ℝ) < (2 : ℝ) ^ (M + 1) := lt_of_lt_of_le hlogN_lt hstep1_r
    have h1 : Real.log (Real.log (N : ℝ)) < Real.log ((2 : ℝ) ^ (M + 1)) :=
      Real.log_lt_log (by linarith) hlt_pow
    rw [Real.log_pow] at h1
    have hM2_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
    push_cast at h1
    nlinarith
  have hN_r : (Erdos535.f 3 N : ℝ) ^ M ≤ (N : ℝ) ^ C := by exact_mod_cast hN
  have hlog_ineq : (M : ℝ) * Real.log (Erdos535.f 3 N : ℝ) ≤ (C : ℝ) * Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (pow_pos hf_pos M) hN_r
    rwa [Real.log_pow, Real.log_pow] at h1
  have hlogf_nn : 0 ≤ Real.log (Erdos535.f 3 N : ℝ) := Real.log_nonneg hf_ge1
  have hlog_goal : Real.log (Erdos535.f 3 N : ℝ) ≤
      (2 * (C : ℝ) + 1) / Real.log (Real.log (N : ℝ)) * Real.log (N : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hloglog_pos]
    nlinarith
  have hexp := Real.exp_le_exp.mpr hlog_goal
  rw [Real.exp_log hf_pos] at hexp
  have hrpow : Real.exp ((2 * (C : ℝ) + 1) / Real.log (Real.log (N : ℝ)) * Real.log (N : ℝ)) =
      (N : ℝ) ^ ((2 * (C : ℝ) + 1) / Real.log (Real.log (N : ℝ))) := by
    rw [Real.rpow_def_of_pos hN_pos, mul_comm]
  rwa [hrpow] at hexp
