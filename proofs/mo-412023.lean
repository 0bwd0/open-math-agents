import OMAStatements.S_mo_412023

theorem OMA.solution : type_of% @OMA.S_mo_412023.main := by
  intro G _ k hk x
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hb : derivedSeries G 1 = ⊥ := by
    rw [derivedSeries_one, commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro g _ h _
    exact mul_comm _ _
  have : derivedSeries G (j + 1) = ⊥ := by
    apply le_antisymm _ bot_le
    calc derivedSeries G (j + 1) ≤ derivedSeries G 1 := by
          apply derivedSeries_antitone; omega
      _ = ⊥ := hb
  rw [this]; simp
