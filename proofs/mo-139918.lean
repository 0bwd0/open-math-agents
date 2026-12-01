import OMAStatements.S_mo_139918

open Finset OMA.S_mo_139918

theorem OMA.solution : type_of% @OMA.S_mo_139918.main := by
  intro X _ R S B href hsym hpack hB hcard
  classical
  let U := S.biUnion (forbidden R)
  have hU : U.card ≤ S.card * B := card_biUnion_le_card_mul _ _ _ hB
  have hne : U ≠ univ := fun he => (not_le_of_gt (hU.trans_lt hcard)) (he ▸ le_rfl)
  obtain ⟨z, hz⟩ : ∃ z, z ∉ U := by
    by_contra! h
    exact hne (eq_univ_of_forall h)
  have hf (x : X) (hx : x ∈ S) : ¬ R x z := by
    intro he
    exact hz (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, he⟩⟩)
  have hzS : z ∉ S := fun h => hf z h (href z)
  refine ⟨insert z S, subset_insert _ _, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases mem_insert.mp hx with hxz | hxS
    · subst x
      rcases mem_insert.mp hy with hyz | hyS
      · exact (hxy hyz.symm).elim
      · exact fun h => hf y hyS (hsym _ _ h)
    · rcases mem_insert.mp hy with hyz | hyS
      · subst y
        exact hf x hxS
      · exact hpack x hxS y hyS hxy
  · rw [card_insert_of_notMem hzS]
    omega
