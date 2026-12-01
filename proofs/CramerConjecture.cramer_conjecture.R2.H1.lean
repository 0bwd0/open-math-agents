import OMAReductions.R_CramerConjecture_cramer_conjecture_R2
-- Credit: @Oceanswave

/-!
For every `n`, the `n`-th prime `p = Nat.nth Nat.Prime n` is nonzero, so `2 ^ (Nat.log 2 p) ≤ p`.
Taking natural logarithms gives `(Nat.log 2 p : ℝ) * Real.log 2 ≤ Real.log p`, and since
`1 / 2 < Real.log 2`, we obtain `(Nat.log 2 p : ℝ) ≤ 2 * Real.log p`. Squaring and combining with
`primeGap n ≤ C * (Nat.log 2 p) ^ 2` for `n ≥ N` yields the big-O bound with constant `4 * C`.
-/

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_R2.H1 := by
  rintro ⟨C, N, hCN⟩
  refine Asymptotics.IsBigO.of_bound (4 * (C : ℝ)) ?_
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  set p := Nat.nth Nat.Prime n
  have hp_prime : Nat.Prime p := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hpow : (2 : ℝ) ^ Nat.log 2 p ≤ (p : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hp_prime.ne_zero
  have hlog : (Nat.log 2 p : ℝ) * Real.log 2 ≤ Real.log p := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hln : (0 : ℝ) ≤ (Nat.log 2 p : ℝ) := Nat.cast_nonneg _
  have hle : (Nat.log 2 p : ℝ) ≤ 2 * Real.log p := by
    linarith [mul_le_mul_of_nonneg_left hlog2.le hln]
  have hsq : (Nat.log 2 p : ℝ) ^ 2 ≤ 4 * (Real.log p) ^ 2 := by
    calc (Nat.log 2 p : ℝ) ^ 2 ≤ (2 * Real.log p) ^ 2 := pow_le_pow_left₀ hln hle 2
      _ = 4 * (Real.log p) ^ 2 := by ring
  have hgap : (primeGap n : ℝ) ≤ (C : ℝ) * (Nat.log 2 p : ℝ) ^ 2 := by
    exact_mod_cast hCN n hn
  calc ‖(primeGap n : ℝ)‖
      = (primeGap n : ℝ) := Real.norm_of_nonneg (Nat.cast_nonneg _)
    _ ≤ (C : ℝ) * (Nat.log 2 p : ℝ) ^ 2 := hgap
    _ ≤ (C : ℝ) * (4 * (Real.log p) ^ 2) := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    _ = 4 * (C : ℝ) * ‖(Real.log p) ^ 2‖ := by rw [Real.norm_of_nonneg (sq_nonneg _)]; ring
