import OMAStatements.S_mo_149684
import Mathlib

open OMA.S_mo_149684

private lemma isHamiltonianCycle_iff_isCircuit_and_spanning {α : Type*} (M : Matroid α) (C : Set α) :
    IsHamiltonianCycle M C ↔ M.IsCircuit C ∧ M.Spanning C := by
  constructor
  · rintro ⟨B, hB, e, _, rfl, hC⟩
    exact ⟨hC, (M.spanning_iff_exists_isBase_subset hC.subset_ground).mpr
      ⟨B, hB, Set.subset_insert e B⟩⟩
  · rintro ⟨hC, hS⟩
    obtain ⟨B, hB, hBC⟩ := hS.exists_isBase_subset
    have hne : B ≠ C := fun h ↦ hC.not_indep (h ▸ hB.indep)
    obtain ⟨e, heC, heB⟩ := Set.exists_of_ssubset (hBC.ssubset_of_ne hne)
    have hBeq : B = C \ {e} :=
      hB.eq_of_subset_indep (hC.sdiff_singleton_indep heC) (Set.subset_sdiff_singleton hBC heB)
    have hCeq : C = insert e B := by
      rw [hBeq, Set.insert_sdiff_self_of_mem heC]
    exact ⟨B, hB, e, ⟨hC.subset_ground heC, heB⟩, hCeq, hC⟩

private lemma isHamiltonianCycle_iff_forall_isBase {α : Type*} (M : Matroid α) (C : Set α) :
    IsHamiltonianCycle M C ↔ C ⊆ M.E ∧ C.Nonempty ∧ ∀ e ∈ C, M.IsBase (C \ {e}) := by
  constructor
  · intro hH
    obtain ⟨hC, hS⟩ := (isHamiltonianCycle_iff_isCircuit_and_spanning M C).mp hH
    refine ⟨hC.subset_ground, hC.nonempty, fun e he ↦ ?_⟩
    have hspan : M.Spanning (C \ {e}) := by
      rw [M.spanning_iff_closure_eq (Set.sdiff_subset.trans hC.subset_ground),
        hC.closure_sdiff_singleton_eq, hS.closure_eq]
    exact hspan.isBase_of_indep (hC.sdiff_singleton_indep he)
  · rintro ⟨hCE, ⟨e₀, he₀⟩, hB⟩
    refine ⟨C \ {e₀}, hB e₀ he₀, e₀, ⟨hCE he₀, by simp⟩,
      (Set.insert_sdiff_self_of_mem he₀).symm, ?_⟩
    rw [M.isCircuit_iff_forall_ssubset]
    refine ⟨⟨fun hI ↦ ?_, hCE⟩, fun I hIC ↦ ?_⟩
    · have heq := (hB e₀ he₀).eq_of_subset_indep hI Set.sdiff_subset
      have : e₀ ∈ C \ {e₀} := heq.symm ▸ he₀
      exact this.2 rfl
    · obtain ⟨e, heC, heI⟩ := Set.exists_of_ssubset hIC
      exact (hB e heC).indep.subset (Set.subset_sdiff_singleton hIC.subset heI)

private lemma isCocircuit_iff_isHyperplane_compl {α : Type*} (M : Matroid α) {C : Set α}
    (hCE : C ⊆ M.E) : M.IsCocircuit C ↔ IsHyperplane M (M.E \ C) := by
  rw [M.isCocircuit_iff_minimal_compl_nonspanning']
  constructor
  · intro hK
    refine ⟨⟨Set.sdiff_subset, hK.prop.1⟩, fun X hX hsub ↦ ?_⟩
    have hYC : M.E \ X ⊆ C := by
      intro x hx
      by_contra hxC
      exact hx.2 (hsub ⟨hx.1, hxC⟩)
    have hCY : C ⊆ M.E \ X :=
      hK.2 ⟨by rw [Set.sdiff_sdiff_cancel_left hX.1]; exact hX.2, Set.sdiff_subset⟩ hYC
    intro x hx
    exact ⟨hX.1 hx, fun hxC ↦ (hCY hxC).2 hx⟩
  · intro hH
    refine ⟨⟨hH.prop.2, hCE⟩, fun Y hY hYC ↦ ?_⟩
    have hsub : M.E \ Y ⊆ M.E \ C :=
      hH.2 ⟨Set.sdiff_subset, hY.1⟩ (Set.sdiff_subset_sdiff_right hYC)
    intro x hxC
    by_contra hxY
    exact (hsub ⟨hCE hxC, hxY⟩).2 hxC

private lemma sdiff_sdiff_singleton_eq_insert {α : Type*} {E C : Set α} {e : α}
    (hCE : C ⊆ E) (heC : e ∈ C) : E \ (C \ {e}) = insert e (E \ C) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨hxE, hnot⟩
    by_cases hxe : x = e
    · exact Or.inl hxe
    · exact Or.inr ⟨hxE, fun hxC ↦ hnot ⟨hxC, hxe⟩⟩
  · rintro (rfl | ⟨hxE, hxC⟩)
    · exact ⟨hCE heC, fun h ↦ h.2 rfl⟩
    · exact ⟨hxE, fun h ↦ hxC h.1⟩

theorem OMA.solution : type_of% @OMA.S_mo_149684.main := by
  intro α M C
  constructor
  · rw [isHamiltonianCycle_iff_isCircuit_and_spanning M C,
      isHamiltonianCycle_iff_isCircuit_and_spanning M✶ C]
    constructor
    · rintro ⟨⟨hC, hS⟩, ⟨hC', hS'⟩⟩
      have hCE : C ⊆ M.E := hC.subset_ground
      refine ⟨hC, hS, ?_, (isCocircuit_iff_isHyperplane_compl M hCE).mp hC'⟩
      rw [M✶.spanning_iff_compl_coindep hCE, M.dual_ground, M.dual_coindep_iff] at hS'
      exact hS'
    · rintro ⟨hC, hS, hInd, hHyp⟩
      have hCE : C ⊆ M.E := hC.subset_ground
      refine ⟨⟨hC, hS⟩, (isCocircuit_iff_isHyperplane_compl M hCE).mpr hHyp, ?_⟩
      rw [M✶.spanning_iff_compl_coindep hCE, M.dual_ground, M.dual_coindep_iff]
      exact hInd
  · rw [isHamiltonianCycle_iff_forall_isBase M C,
      isHamiltonianCycle_iff_forall_isBase M✶ C, M.dual_ground]
    constructor
    · rintro ⟨⟨hCE, hCne, hB⟩, ⟨_, _, hB'⟩⟩
      refine ⟨hCE, hCne, fun e he ↦ ⟨hB e he, ?_⟩⟩
      have hBe' := (M.dual_isBase_iff'.mp (hB' e he)).1
      rwa [sdiff_sdiff_singleton_eq_insert hCE he] at hBe'
    · rintro ⟨hCE, hCne, hB⟩
      refine ⟨⟨hCE, hCne, fun e he ↦ (hB e he).1⟩, ⟨hCE, hCne, fun e he ↦ ?_⟩⟩
      rw [M.dual_isBase_iff', sdiff_sdiff_singleton_eq_insert hCE he]
      exact ⟨(hB e he).2, Set.sdiff_subset.trans hCE⟩
