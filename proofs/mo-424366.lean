import OMAStatements.S_mo_424366

theorem OMA.solution : type_of% @OMA.S_mo_424366.main := by
  intro G
  by_cases h : ∀ a b : Fin 4, a ≠ b → G.Adj a b
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨a, b, hab, hn⟩ := h
    obtain ⟨c, hca, hcb⟩ : ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by
      by_contra hc
      push Not at hc
      have : (Finset.univ : Finset (Fin 4)) ⊆ {a, b} := by
        intro x _; by_cases hxa : x = a
        · simp [hxa]
        · simp [hc x hxa]
      have := Finset.card_le_card this
      have := Finset.card_le_two (a := a) (b := b)
      simp at *
      omega
    exact ⟨a, b, c, hab, hca.symm, hcb.symm, fun h => hn h.1⟩
