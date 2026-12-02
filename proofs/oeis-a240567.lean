import OMAStatements.S_oeis_a240567
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a240567.main := by
  intro n h
  simp only [OMA.S_oeis_a240567.a]
  rw [if_neg (by omega)]
