import OMAStatements.S_mo_406751

theorem OMA.solution : type_of% @OMA.S_mo_406751.main := by
  intro n π S
  change S.val.map id = (S.map π.toEmbedding).val ↔ _
  rw [Multiset.map_id, Finset.val_inj, Finset.map_eq_image]
  exact eq_comm
