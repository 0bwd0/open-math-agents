import OMAStatements.S_mo_359739
import Mathlib
open OMA.S_mo_359739

theorem OMA.solution : type_of% @OMA.S_mo_359739.main := by
  intro n
  induction n with
  | zero => simp [u]
  | succ n ih =>
    have hn : (0:ℝ) ≤ n := by positivity
    have hx : 1 ≤ u n := by linarith
    have h := Real.add_one_le_exp (u n / 2)
    have hsq := mul_self_le_mul_self (by linarith : 0 ≤ u n / 2 + 1) h
    have he : Real.exp (u n) = Real.exp (u n / 2) * Real.exp (u n / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [u, he, Nat.cast_succ]
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hx]