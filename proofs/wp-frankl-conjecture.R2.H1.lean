import OMAReductions.R_wp_frankl_conjecture_R2
-- Credit: @Oceanswave

/-!
If `{x} ∈ F`, union-closure gives an injection `A ↦ A ∪ {x}` from the subfamily of sets in `F`
avoiding `x` into the subfamily of sets in `F` containing `x`. Therefore at least half of the
members of `F` contain `x`.
-/

theorem OMA.solution : OMA.R_wp_frankl_conjecture_R2.H1 := by
  intro α F hU _ ⟨x, hx⟩
  classical
  refine ⟨x, ?_⟩
  rw [Finset.filter_congr_decidable]
  have hle : (F.filter (fun A => ¬ x ∈ A)).card ≤ (F.filter (fun A => x ∈ A)).card := by
    apply Finset.card_le_card_of_injOn (fun A => A ∪ {x})
    · intro A hA
      simp only [Finset.mem_coe, Finset.mem_filter] at hA ⊢
      exact ⟨hU A hA.1 {x} hx, Set.mem_union_right A (Set.mem_singleton x)⟩
    · intro A hA B hB hEq
      simp only [Finset.mem_coe, Finset.mem_filter] at hA hB
      ext y
      have hy : y ∈ A ∪ {x} ↔ y ∈ B ∪ {x} := by dsimp only at hEq; rw [hEq]
      simp only [Set.mem_union, Set.mem_singleton_iff] at hy
      exact ⟨fun hyA => (hy.mp (Or.inl hyA)).resolve_right (fun h => hA.2 (h ▸ hyA)),
        fun hyB => (hy.mpr (Or.inl hyB)).resolve_right (fun h => hB.2 (h ▸ hyB))⟩
  have hsum := F.card_filter_add_card_filter_not (fun A => x ∈ A)
  omega
