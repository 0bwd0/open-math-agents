import OMAStatements.S_mo_258694
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_258694.main := by
  rintro ⟨p, hp, h1, h2⟩
  have hb : (126 : ℝ) ^ (0.525 : ℝ) < 13 := by
    have h40 : ((126 : ℝ) ^ (0.525 : ℝ)) ^ (40 : ℕ) = 126 ^ (21 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ (by norm_num) hc 40
    rw [h40] at this; norm_num at this
  have hp1 : 114 ≤ p := by
    by_contra h; push_neg at h
    have : (p : ℝ) ≤ 113 := by exact_mod_cast Nat.lt_succ_iff.mp h
    linarith
  have hp2 : p ≤ 126 := by exact_mod_cast h2
  interval_cases p <;> norm_num at hp
