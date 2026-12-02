import OMAStatements.S_mo_211839

theorem OMA.solution : type_of% @OMA.S_mo_211839.main := by
  intro a b c ha hb hc
  refine ⟨![0, 1, 0, -c / a], ![0, 0, a, b], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t h
    have h1 := h 1
    have h2 := h 2
    simp at h1 h2
    refine ⟨h1, ?_⟩
    rcases h2 with h2 | h2
    · exact h2
    · exact absurd h2 ha
  all_goals simp
  field_simp
