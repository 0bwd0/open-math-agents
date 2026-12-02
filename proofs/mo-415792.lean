import OMAStatements.S_mo_415792
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_415792.main := by
  have h1 := (Asymptotics.IsEquivalent.refl (u := fun n : ℕ => (n : ℝ) ^ (n - 2))
    (l := Filter.atTop)).div Stirling.factorial_isEquivalent_stirling
  refine h1.congr_right ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpow : (n : ℝ) ^ (n - 2) * (n : ℝ) ^ 2 = (n : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  have hr : (n : ℝ) ^ (-(5 / 2 : ℝ)) = ((n : ℝ) ^ 2 * Real.sqrt n)⁻¹ := by
    rw [Real.rpow_neg hn0.le, show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num,
      Real.rpow_add hn0, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hs : Real.sqrt (2 * n * Real.pi) = Real.sqrt (2 * Real.pi) * Real.sqrt n := by
    rw [← Real.sqrt_mul (by positivity)]; ring_nf
  have he : Real.exp n = Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul]; simp
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hs2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  simp only [Pi.div_apply]
  rw [hr, hs, he, div_pow, ← hpow]
  have hE : 0 < Real.exp 1 := Real.exp_pos 1
  field_simp

