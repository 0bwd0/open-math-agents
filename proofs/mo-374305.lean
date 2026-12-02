import OMAStatements.S_mo_374305
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_374305.main := by
  intro k hk1 hk8
  interval_cases k <;> norm_num [Nat.factorial]
