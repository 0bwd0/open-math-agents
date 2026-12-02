import OMAStatements.S_mo_229999

theorem OMA.solution : type_of% @OMA.S_mo_229999.main := by
  intro S _ I R A B hR hA hB hB' hAB
  have hne : A ≠ B := fun h => hB' (h ▸ hA)
  have hnot : B ∉ R.erase A := fun h => hB' (Finset.mem_of_mem_erase h)
  refine ⟨insert B (R.erase A), ?_, ?_, ?_, Finset.mem_insert_self _ _, ?_⟩
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact hB
    · exact hR (Finset.mem_of_mem_erase hC)
  · rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_add_one hA]
  · simp [Finset.mem_insert, Finset.mem_erase, hne]
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hx⟩
    apply Finset.mem_biUnion.mpr
    by_cases h : C = A
    · subst C
      exact ⟨B, Finset.mem_insert_self _ _, hAB hx⟩
    · exact ⟨C, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hC⟩), hx⟩
