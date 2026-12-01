import OMAReductions.R_Erdos52_erdos_52_R1_H2_R1
-- Credit: @Oceanswave

/-!
Choose `m = ⌈1 / ε⌉ + 1 ≥ 1`, so `1 / m ≤ ε`, and obtain `A > 0` from the integer moment hypothesis
at `m`. Set `C = A⁻¹`. The case `|S| = 0` is immediate since `2 - ε > 0`. For `|S| ≥ 1`,
`|S|^(2 + 1/m) ≤ |S|^(2 + ε) < E(S)` raises to `|S|^(2m + 1) < E(S)^m`, so the hypothesis yields
`|S|^(2m - 1) ≤ (A * M)^m`, whose `m`-th root gives `|S|^(2 - ε) ≤ |S|^(2 - 1/m) ≤ A * M`.
-/

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R1_H2_R1.H1 := by
  intro E P h ε hε hε1
  let m : ℕ := Nat.ceil (1 / ε) + 1
  have hm : 1 ≤ m := Nat.succ_pos _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hinv : 1 / (m : ℝ) ≤ ε := by
    have hceil : 1 / ε ≤ (m : ℝ) :=
      (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast Nat.le_succ (Nat.ceil (1 / ε)))
    have h1 : 1 ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp hceil
    exact (div_le_iff₀ hm_pos).mpr (by rw [mul_comm]; exact h1)
  obtain ⟨A, hA, hAm⟩ := h m hm
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  refine ⟨(A : ℝ)⁻¹, inv_pos.mpr hA_pos, fun S M hP hE => ?_⟩
  by_cases hS : S.card = 0
  · rw [hS, Nat.cast_zero, Real.zero_rpow (by linarith : (2 : ℝ) - ε ≠ 0), mul_zero]
    exact Nat.cast_nonneg _
  · have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS
    have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := by linarith
    have hEm : S.card ^ (2 * m + 1) < (E S) ^ m := by
      have hlt : (S.card : ℝ) ^ (2 + 1 / (m : ℝ)) < (E S : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hS1 (by linarith)).trans_lt hE
      have hpow : ((S.card : ℝ) ^ (2 + 1 / (m : ℝ))) ^ m < (E S : ℝ) ^ m :=
        pow_lt_pow_left₀ hlt (Real.rpow_nonneg hS0 _) (by omega)
      have hlhs : ((S.card : ℝ) ^ (2 + 1 / (m : ℝ))) ^ m = (S.card : ℝ) ^ (2 * m + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hS0, add_mul, one_div_mul_cancel hm_pos.ne']
        have hexp : 2 * (m : ℝ) + 1 = ((2 * m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_natCast]
      rw [hlhs] at hpow
      exact_mod_cast hpow
    have hbound : (S.card : ℝ) ^ (2 * m - 1) ≤ ((A : ℝ) * (M : ℝ)) ^ m := by
      exact_mod_cast hAm S M hP hEm
    have hrhs : ((S.card : ℝ) ^ (2 - 1 / (m : ℝ))) ^ m = (S.card : ℝ) ^ (2 * m - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS0, sub_mul, one_div_mul_cancel hm_pos.ne']
      have hexp : 2 * (m : ℝ) - 1 = ((2 * m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hexp, Real.rpow_natCast]
    rw [← hrhs] at hbound
    have hle1 : (S.card : ℝ) ^ (2 - 1 / (m : ℝ)) ≤ (A : ℝ) * (M : ℝ) :=
      le_of_pow_le_pow_left₀ (by omega) (by positivity) hbound
    have hle2 : (S.card : ℝ) ^ (2 - ε) ≤ (A : ℝ) * (M : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hS1 (by linarith)).trans hle1
    exact (inv_mul_le_iff₀ hA_pos).mpr hle2
