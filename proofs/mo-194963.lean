import OMAStatements.S_mo_194963

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_194963.main := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
