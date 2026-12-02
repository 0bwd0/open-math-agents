import OMAStatements.S_mo_104889

theorem OMA.solution : type_of% @OMA.S_mo_104889.main := by
  intro n
  constructor <;> unfold OMA.S_mo_104889.Q <;> ring
