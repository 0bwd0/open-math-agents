import OMAStatements.S_mo_510869
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510869.main := by
  refine ⟨-484 / 1587, 1600 / 1587, -243 / 1587, by norm_num, by norm_num, by norm_num,
    ⟨2640 / 12167, by norm_num⟩, ?_, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    nlinarith [mul_self_nonneg r]
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0] at hr
      norm_num at hr
    set q : ℚ := |40 / (23 * r)|
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast abs_nonneg (40 / (23 * r))
    have hq_sq : (q : ℚ) ^ 2 = 3 := by
      simp only [q, sq_abs]
      have hrr : r * r = 1600 / 1587 := hr.symm
      field_simp [hr0]
      nlinarith
    have hreal : (q : ℝ) = Real.sqrt 3 := by
      have hsq : (q : ℝ) ^ 2 = 3 := by exact_mod_cast hq_sq
      rw [← Real.sqrt_sq hq_nonneg, hsq]
    exact (Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 3)) ⟨q, hreal⟩
  · rintro ⟨r, hr⟩
    nlinarith [mul_self_nonneg r]
