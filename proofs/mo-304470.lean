import OMAStatements.S_mo_304470
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304470.main := by
  intro X _ hinf hanti hT2
  letI := OMA.S_mo_304470.orderTop X
  have hsing : ∀ x : X, {y : X | ¬ x ≤ y}ᶜ ⊆ {x} ∧ {y : X | ¬ y ≤ x}ᶜ ⊆ {x} := by
    intro x
    constructor
    · intro y hy
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at hy
      by_contra hne
      exact hanti x y (fun e => hne (Set.mem_singleton_iff.2 e.symm)) hy
    · intro y hy
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at hy
      by_contra hne
      exact hanti y x (fun e => hne (Set.mem_singleton_iff.2 e)) hy
  have key : ∀ U : Set X, IsOpen U → U = ∅ ∨ Uᶜ.Finite := by
    intro U hU
    change TopologicalSpace.GenerateOpen _ U at hU
    induction hU with
    | basic s hs =>
      right
      rcases hs with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact (Set.finite_singleton x).subset (hsing x).1
      · exact (Set.finite_singleton x).subset (hsing x).2
    | univ => right; simp
    | inter s t _ _ ihs iht =>
      rcases ihs with rfl | hs
      · left; simp
      rcases iht with rfl | ht
      · left; simp
      right
      rw [Set.compl_inter]
      exact hs.union ht
    | sUnion S _ ih =>
      by_cases h : ∃ s ∈ S, s ≠ ∅
      · obtain ⟨s, hsS, hne⟩ := h
        right
        rcases ih s hsS with h | h
        · exact absurd h hne
        · exact h.subset (Set.compl_subset_compl.2 (Set.subset_sUnion_of_mem hsS))
      · left
        push_neg at h
        exact Set.sUnion_eq_empty.2 h
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := t2_separation hab
  have hu' : uᶜ.Finite := by
    rcases key u hu with h | h
    · rw [h] at hau; exact absurd hau (Set.notMem_empty a)
    · exact h
  have hv' : vᶜ.Finite := by
    rcases key v hv with h | h
    · rw [h] at hbv; exact absurd hbv (Set.notMem_empty b)
    · exact h
  apply Set.infinite_univ (α := X)
  refine (hu'.union hv').subset ?_
  intro x _
  by_contra hx
  simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hx
  exact Set.disjoint_left.1 huv hx.1 hx.2

