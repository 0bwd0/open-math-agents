import OMAReductions.R_oeis_a287238_R1

/-!
# Proof of `oeis-a287238.R1.H1`: base-3 integer logarithm bound to real logarithm bound

Given naturals `k > 1`, `C`, `N` such that `preimageCount n ≤ C * (Nat.log 3 n) ^ k` for all even
`n ≥ N`, take real exponent `(k : ℝ) > 1`, real constant `(C : ℝ)`, and threshold `max N 2`.
Since `3 ^ (Nat.log 3 n) ≤ n` and `Real.exp 1 < 3` implies `1 ≤ Real.log 3`, we have
`(Nat.log 3 n : ℝ) ≤ Real.log n`, yielding `(preimageCount n : ℝ) ≤ C * (Real.log n) ^ (k : ℝ)`.
-/

theorem OMA.solution : OMA.R_oeis_a287238_R1.H1 := by
  rintro ⟨k, hk, C, N, hN⟩
  refine ⟨(k : ℝ), by exact_mod_cast hk, (C : ℝ), max N 2, fun n heven hn => ?_⟩
  have hNle : N ≤ n := le_trans (le_max_left N 2) hn
  have h2le : 2 ≤ n := le_trans (le_max_right N 2) hn
  have hnat : OMA.S_oeis_a287238.preimageCount n ≤ C * Nat.log 3 n ^ k := hN n heven hNle
  have hcast : (OMA.S_oeis_a287238.preimageCount n : ℝ) ≤ (C : ℝ) * ((Nat.log 3 n : ℝ) ^ k) := by
    exact_mod_cast hnat
  have hpow : ((3 : ℕ) ^ Nat.log 3 n : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 3 (by omega : n ≠ 0)
  have hlog3_ge_one : (1 : ℝ) ≤ Real.log 3 := by
    have hexp : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : Real.log (Real.exp 1) ≤ Real.log 3 :=
      Real.log_le_log (Real.exp_pos 1) hexp.le
    simpa [Real.log_exp] using h1
  have hlog_le : (Nat.log 3 n : ℝ) ≤ Real.log (n : ℝ) := by
    have hpos3 : (0 : ℝ) < (3 : ℝ) ^ Nat.log 3 n := by positivity
    have hle := Real.log_le_log hpos3 (by simpa using hpow)
    rw [Real.log_pow] at hle
    have hnn : (0 : ℝ) ≤ (Nat.log 3 n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpow_le : (Nat.log 3 n : ℝ) ^ k ≤ (Real.log (n : ℝ)) ^ k :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hlog_le k
  calc (OMA.S_oeis_a287238.preimageCount n : ℝ)
      ≤ (C : ℝ) * ((Nat.log 3 n : ℝ) ^ k) := hcast
    _ ≤ (C : ℝ) * ((Real.log (n : ℝ)) ^ k) :=
        mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg C)
    _ = (C : ℝ) * (Real.log (n : ℝ)) ^ (k : ℝ) := by rw [Real.rpow_natCast]
