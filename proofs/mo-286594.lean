import OMAStatements.S_mo_286594

theorem OMA.solution : type_of% @OMA.S_mo_286594.main := by
  intro n s hs
  by_contra hne
  push Not at hne
  have hdisj : Disjoint s (s.image (fun a => aᶜ)) := by
    rw [Finset.disjoint_left]
    intro a ha hb'
    obtain ⟨b, hbs, rfl⟩ := Finset.mem_image.1 hb'
    obtain ⟨i, hi⟩ := hne b hbs bᶜ ha
    simp [Finset.mem_compl] at hi
  have hinj : (s.image (fun a => aᶜ)).card = s.card :=
    Finset.card_image_of_injective _ compl_injective
  have hle : (s ∪ s.image (fun a => aᶜ)).card ≤ 2 ^ n := by
    have := Finset.card_le_univ (s ∪ s.image (fun a => aᶜ))
    simpa [Fintype.card_finset] using this
  rw [Finset.card_union_of_disjoint hdisj, hinj] at hle
  omega
