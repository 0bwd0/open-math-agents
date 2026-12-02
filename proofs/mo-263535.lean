import OMAStatements.S_mo_263535

theorem OMA.solution : type_of% @OMA.S_mo_263535.main := by
  intro n G _ h
  have := G.sum_degrees_eq_twice_card_edges
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  exact ⟨n / 2, by omega⟩
