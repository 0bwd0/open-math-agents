import OMAStatements.S_mo_435891
import Mathlib

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  constructor
  · ext n
    cases n with
    | zero =>
      simp
    | succ n =>
      simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_dFun, Nat.factorial_succ]
      ring
  · ext n
    cases n with
    | zero =>
      simp
    | succ n =>
      rw [mul_assoc, map_mul, PowerSeries.coeff_succ_X_mul, map_sub,
        PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), sub_zero,
        PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
      have h4 : (4 : ℚ) ^ n = (2 : ℚ) ^ (2 * n) := by
        rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [h4, show (2 : ℚ) * ((2 : ℚ) ^ (2 * n) * (2 : ℚ) ^ n ^ 2) =
          (2 : ℚ) ^ (1 + 2 * n + n ^ 2) by rw [pow_add, pow_add, pow_one]; ring]
      congr 1
      ring
