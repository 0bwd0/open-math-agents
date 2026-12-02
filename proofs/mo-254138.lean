import OMAStatements.S_mo_254138
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_254138.main := by
  intro x n
  have ht : ∑ i ∈ range n, (x (i+1)-x i) = x n - x 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  have he (t : ℝ) : 2 * max t 0 = |t| + t := by
    by_cases h : 0 ≤ t
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · have h' : t ≤ 0 := le_of_not_ge h
      rw [max_eq_right h', abs_of_nonpos h']; ring
  rw [mul_sum]
  simp_rw [he]
  rw [sum_add_distrib, ht]
  ring
