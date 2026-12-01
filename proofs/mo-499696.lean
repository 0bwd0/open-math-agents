import OMAStatements.S_mo_499696
import Mathlib

open Set OMA.S_mo_499696

private theorem clopen_of_global {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {C : Set X} (h : GlobalIn univ C) : IsClopen C := by
  obtain ⟨n,U,V,hUV,rfl⟩ := h
  have aux (A : Set X) (ha : RetroOpenIn univ A) : IsClopen A := by
    have hc := ha.2.2 univ (Subset.rfl) isOpen_univ isCompact_univ
    simp only [inter_univ] at hc
    exact ⟨hc.isClosed, ha.2.1⟩
  apply isClopen_iUnion_of_finite
  intro i
  exact (aux _ (hUV i).1).diff (aux _ (hUV i).2)

private theorem localOpen {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    {W A : Set X} (hw : W ≠ univ) (ha : IsOpen A) (hs : A ⊆ W) : RetroOpenIn W A := by
  refine ⟨hs, ha, ?_⟩
  intro K hk ho hc
  have hcl : IsClopen K := ⟨hc.isClosed, ho⟩
  rcases isClopen_iff.mp hcl with he | he
  · simp [he]
  · exfalso
    apply hw
    simpa [he] using hk

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499696.main) := by
  intro h
  let C : Set unitInterval := {0}ᶜ
  have ho : IsOpen C := isClosed_singleton.isOpen_compl
  have hl : LocallyConstructible C := by
    intro x
    obtain ⟨y,hy⟩ := exists_ne x
    let W : Set unitInterval := {y}ᶜ
    have hw : IsOpen W := isClosed_singleton.isOpen_compl
    have hn : W ≠ univ := by simp [W]
    refine ⟨W, hw, ?_, 1, fun _ => C ∩ W, fun _ => ∅, ?_, ?_⟩
    · simpa [W] using hy.symm
    · intro i
      exact ⟨localOpen hn (ho.inter hw) inter_subset_right, localOpen hn isOpen_empty (empty_subset _)⟩
    · simp only [diff_empty, iUnion_const]
  have hc := clopen_of_global ((h unitInterval C).mp hl)
  rcases isClopen_iff.mp hc with he | he
  · have hm : (1 : unitInterval) ∈ C := by simp [C]
    simp [he] at hm
  · have hm : (0 : unitInterval) ∉ C := by simp [C]
    simp [he] at hm
