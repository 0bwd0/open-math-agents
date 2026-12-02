import OMAStatements.S_mo_440614
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_440614.main := by
  intro a h n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, ih, Nat.factorial_succ]
    push_cast
    ring
