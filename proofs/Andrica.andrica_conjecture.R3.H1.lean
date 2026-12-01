import OMAReductions.R_Andrica_andrica_conjecture_R3
-- Credit: @Oceanswave

/-!
Since `Nat.nth Nat.Prime` is strictly monotone, `p_n + 1 ≤ p_{n+1}`. Casting the integer bound
`(p_{n+1} - p_n - 1)^2 < 4 * p_n = (2 * √p_n)^2` to `ℝ` gives `p_{n+1} - p_n - 1 < 2 * √p_n`,
so `p_{n+1} < (√p_n + 1)^2` and hence `√p_{n+1} - √p_n < 1`.
-/

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R3.H1 := by
  intro h n
  set p := n.nth Nat.Prime
  set q := (n + 1).nth Nat.Prime
  have hpq : p + 1 ≤ q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  have hnat : ((q - p - 1 : ℕ) : ℝ) ^ 2 < 4 * (p : ℝ) := by exact_mod_cast h n
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at hnat
  have hsp : Real.sqrt p ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hsq : ((q : ℝ) - (p : ℝ) - 1) ^ 2 < (2 * Real.sqrt p) ^ 2 := by
    linarith [show (2 * Real.sqrt p) ^ 2 = 4 * Real.sqrt p ^ 2 by ring]
  have hlt : (q : ℝ) - (p : ℝ) - 1 < 2 * Real.sqrt p :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hq : (q : ℝ) < (Real.sqrt p + 1) ^ 2 := by
    linarith [show (Real.sqrt p + 1) ^ 2 = Real.sqrt p ^ 2 + 2 * Real.sqrt p + 1 by ring]
  linarith [(Real.sqrt_lt' (by positivity : (0 : ℝ) < Real.sqrt p + 1)).mpr hq]
