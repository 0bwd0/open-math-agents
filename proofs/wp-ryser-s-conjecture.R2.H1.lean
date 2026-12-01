import OMAReductions.R_wp_ryser_s_conjecture_R2
-- Credit: @Oceanswave

/-!
If `H` is empty, `T = ∅` and `M = ∅` work trivially. Otherwise, take a singleton matching `M = {e₀}`
for any `e₀ ∈ H` and let `T` be the image of `H` selecting the unique part-`0` vertex of each edge.
Then `T` hits every edge of `H` and `|T| ≤ |H| ≤ r - 1 = (r - 1) * |M|`.
-/

theorem OMA.solution : OMA.R_wp_ryser_s_conjecture_R2.H1 := by
  intro r hr V _ _ part H hcard hpart
  rcases H.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · exact ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, ∅, Finset.Subset.refl _,
      fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
  · let pick : {e // e ∈ H} → V := fun e => (hpart e.1 e.2 ⟨0, by omega⟩).exists.choose
    refine ⟨H.attach.image pick, fun e he => ?_, {e₀}, Finset.singleton_subset_iff.mpr he₀,
      fun e he f hf hne => (hne ((Finset.mem_singleton.mp he).trans (Finset.mem_singleton.mp hf).symm)).elim, ?_⟩
    · exact ⟨pick ⟨e, he⟩, Finset.mem_inter.mpr
        ⟨(hpart e he ⟨0, by omega⟩).exists.choose_spec.1,
          Finset.mem_image_of_mem pick (Finset.mem_attach H ⟨e, he⟩)⟩⟩
    · rw [Finset.card_singleton, mul_one]
      exact Finset.card_image_le.trans (Finset.card_attach.le.trans hcard)
