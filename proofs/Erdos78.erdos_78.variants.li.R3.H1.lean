import OMAReductions.R_Erdos78_erdos_78_variants_li_R3

open Filter Real ComplexityTheory

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_R3.H1 := by
  rintro ⟨C, hC, adj, hpoly, hev⟩
  refine ⟨(C : ℝ), by exact_mod_cast hC, adj, hpoly, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have h3pow : 3 ^ Nat.log 3 n ≤ n := Nat.pow_log_le_self 3 (by omega)
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    have he3 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he3
  have hlog_le : (Nat.log 3 n : ℝ) ≤ Real.log (n : ℝ) := by
    have hpow_r : ((3 : ℝ) ^ Nat.log 3 n) ≤ (n : ℝ) := by exact_mod_cast h3pow
    have hlog_pow : Real.log ((3 : ℝ) ^ Nat.log 3 n) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hpow_r
    rw [Real.log_pow] at hlog_pow
    have hnn : (0 : ℝ) ≤ (Nat.log 3 n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpow_le : ((Nat.log 3 n ^ C : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ (C : ℝ) := by
    rw [Nat.cast_pow, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hlog_le C
  have hceil : Nat.log 3 n ^ C ≤ ⌈(Real.log (n : ℝ)) ^ (C : ℝ)⌉₊ :=
    Nat.le_ceil _ |>.trans' (by exact_mod_cast hpow_le) |> fun _ => by
      exact_mod_cast (le_trans hpow_le (Nat.le_ceil _))
  exact ⟨hn.1.mono hceil, hn.2.mono hceil⟩
