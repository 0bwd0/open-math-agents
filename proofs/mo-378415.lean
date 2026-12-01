import OMAStatements.S_mo_378415
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_378415.main := by
  constructor
  · decide
  · intro n hp hn
    interval_cases n <;> decide +kernel
