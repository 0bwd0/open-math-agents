import OMAStatements.S_mo_273643

theorem OMA.solution : type_of% @OMA.S_mo_273643.main := by
  intro M N d A sparse rows
  let support := fun i => Finset.univ.filter fun j => A i j = true
  refine ⟨(rows.biUnion support)ᶜ, ?_, ?_⟩
  · rw [Finset.card_compl, Fintype.card_fin]
    exact Nat.sub_le_sub_left
      (Finset.card_biUnion_le_card_mul rows support d fun i _ => sparse i) N
  · intro i hi j hj
    apply Bool.eq_false_iff.mpr
    intro h
    exact (Finset.mem_compl.mp hj) (Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩)
