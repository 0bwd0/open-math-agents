import OMAStatements.S_mo_301313

theorem OMA.solution : type_of% @OMA.S_mo_301313.main := by
  intro n A h k f g hf _
  have hk : k ≤ 1 := by simpa using Fintype.card_le_of_injective f hf
  interval_cases k
  · exact ⟨1, by simp⟩
  · rw [Matrix.det_fin_one]
    change A (f 0) (g 0) ∈ Set.range SignType.cast
    rw [Subsingleton.elim (f 0) 0]
    rcases h (g 0) with h | h | h
    · exact ⟨0, by simpa using h.symm⟩
    · exact ⟨1, by simpa using h.symm⟩
    · exact ⟨-1, by simpa using h.symm⟩
