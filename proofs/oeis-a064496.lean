import OMAStatements.S_oeis_a064496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a064496.main := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num, ?_⟩
  · rintro k ⟨hk0, hk⟩
    by_contra h
    push Not at h
    interval_cases k <;> simp_all
  · rintro p hp - ⟨⟨-, h7⟩, -⟩
    have h3 : (p + 1) % 3 = 0 := by omega
    obtain ⟨m, hm⟩ : 3 ∣ p + 1 := Nat.dvd_of_mod_eq_zero h3
    have hp2 := hp.two_le
    have hm0 : 0 < m := by omega
    refine ⟨p, m, p * m, by omega, hm0, by positivity, ?_⟩
    have hmq : (p : ℚ) + 1 = 3 * m := by exact_mod_cast hm
    have hp0 : (p : ℚ) ≠ 0 := by positivity
    have hm0' : (m : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    linarith
