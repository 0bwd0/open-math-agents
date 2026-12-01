import OMAStatements.S_mo_440614
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_440614.main := by
  intro a h n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_assoc]
