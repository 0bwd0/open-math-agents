import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H2_R1
import Mathlib

/-! Proof of the real-power clearing step. -/

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1.H1 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hεk : (1 : ℝ) < ε * (k : ℝ) := by
    have h := (div_lt_iff₀ hε).mp hk
    rw [mul_comm] at h
    exact h
  have hkpos : 0 < k := by
    have hpos : (0 : ℝ) < (k : ℝ) := by
      have h1 : (0 : ℝ) < 1 / ε := one_div_pos.mpr hε
      exact lt_trans h1 hk
    exact_mod_cast hpos
  refine ⟨k, hkpos, ?_⟩
  intro x B hprem
  by_cases hx0 : x = 0
  · subst hx0
    rw [Nat.zero_pow (show 0 < k + 1 by omega)]
    exact Nat.zero_le _
  · have hx1nat : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx0
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1nat
    have hx0r : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
    have hexp : ((k : ℝ) + 1) ≤ (1 + ε) * (k : ℝ) := by
      have hring : (1 + ε) * (k : ℝ) = (k : ℝ) + ε * (k : ℝ) := by ring
      rw [hring]
      linarith [hεk]
    have hreal : (x : ℝ) ^ (k + 1) ≤ (B : ℝ) ^ k := by
      have e1 : (x : ℝ) ^ (k + 1) = (x : ℝ) ^ ((k : ℝ) + 1) := by
        have hcast : ((k : ℝ) + 1) = (((k + 1 : ℕ) : ℝ)) := by push_cast; ring
        rw [hcast, Real.rpow_natCast]
      calc (x : ℝ) ^ (k + 1) = (x : ℝ) ^ ((k : ℝ) + 1) := e1
        _ ≤ (x : ℝ) ^ ((1 + ε) * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 hexp
        _ = ((x : ℝ) ^ (1 + ε)) ^ ((k : ℝ)) := Real.rpow_mul hx0r (1 + ε) (k : ℝ)
        _ ≤ (B : ℝ) ^ ((k : ℝ)) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hx0r (1 + ε)) hprem (Nat.cast_nonneg k)
        _ = (B : ℝ) ^ k := Real.rpow_natCast (B : ℝ) k
    have hcast2 : ((x ^ (k + 1) : ℕ) : ℝ) ≤ ((B ^ k : ℕ) : ℝ) := by
      push_cast
      exact hreal
    exact_mod_cast hcast2
