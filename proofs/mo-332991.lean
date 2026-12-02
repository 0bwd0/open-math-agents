import OMAStatements.S_mo_332991
import Mathlib

open Function in
theorem OMA.solution : type_of% @OMA.S_mo_332991.main := by
  intro d n
  refine ⟨⟨fun _ l => EuclideanSpace.single l 1, ?_⟩, ?_⟩
  · intro v v' h
    funext i
    ext l
    have := h i l
    simpa [EuclideanSpace.inner_single_left] using this
  · intro k hk q
    obtain ⟨i, hi⟩ : ∃ i, k i < d := by
      by_contra hc
      push Not at hc
      have : ∑ _i : Fin n, d ≤ ∑ i, k i := Finset.sum_le_sum (fun i _ => hc i)
      simp at this
      omega
    set W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range (q i)) with hW
    have hWt : W ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank ℝ W ≤ k i := by
        have := finrank_range_le_card (R := ℝ) (b := q i)
        simpa [Set.finrank] using this
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at h1
      omega
    refine ⟨i, W, hWt, W.reflection, ?_⟩
    intro v hv hinj hvi hne
    have hRi : W.reflection (v i) ≠ v i := by
      rw [Ne, W.reflection_eq_self_iff]; exact hvi
    refine ⟨update v i (W.reflection (v i)), ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj; simp [hv]
      · simp [update_of_ne hj, hv]
    · intro a b hab
      by_cases ha : a = i <;> by_cases hb : b = i
      · rw [ha, hb]
      · subst ha
        simp only [update_self, update_of_ne hb] at hab
        exact absurd hab.symm (hne b hb)
      · subst hb
        simp only [update_self, update_of_ne ha] at hab
        exact absurd hab (hne a ha)
      · simp only [update_of_ne ha, update_of_ne hb] at hab
        exact hinj hab
    · intro h
      apply hRi
      have := congrFun h i
      simpa using this
    · intro j l
      by_cases hj : j = i
      · subst hj
        have hq : q j l ∈ W := Submodule.subset_span ⟨l, rfl⟩
        rw [update_self]
        conv_lhs => rw [← (W.reflection_eq_self_iff _).mpr hq]
        exact LinearIsometryEquiv.inner_map_map _ _ _
      · rw [update_of_ne hj]
