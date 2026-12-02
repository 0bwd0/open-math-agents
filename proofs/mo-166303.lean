import OMAStatements.S_mo_166303

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_166303.main := by
  repeat' first | apply And.intro | decide +kernel
