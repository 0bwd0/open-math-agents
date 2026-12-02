import OMAStatements.S_mo_455218

theorem OMA.solution : type_of% @OMA.S_mo_455218.main := by
  intro n h1 h3 w
  interval_cases n <;> revert w <;> decide +kernel
