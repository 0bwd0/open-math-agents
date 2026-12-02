import OMAStatements.S_mo_345722

theorem OMA.solution : type_of% @OMA.S_mo_345722.main := by
  intro G _ p _ _ P
  exact P.card_eq_index_normalizer
