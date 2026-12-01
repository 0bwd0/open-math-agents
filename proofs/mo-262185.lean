import OMAStatements.S_mo_262185
import Mathlib

open Set Filter Topology
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_262185.main := by
  classical
  intro B C _ _ _ _ _ _ _ _ _ _ _ _ _ ψ hc hs
  let H := Subgroup.connectedComponentOfOne B
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds (1 : B)
  let L := Subgroup.closure K
  have hopen : IsOpen (L : Set B) := L.isOpen_of_mem_nhds (mem_of_superset hK Subgroup.subset_closure)
  have hle : H ≤ L := (show IsClopen (L : Set B) from ⟨L.isClosed_of_isOpen hopen, hopen⟩).connectedComponent_subset L.one_mem
  let S := K ∪ K⁻¹
  have hcomp (n : ℕ) : IsCompact (S ^ n) := by
    induction n with
    | zero => simpa using (isCompact_singleton (x := (1 : B)))
    | succ n ih => rw [pow_succ]; exact ih.mul (hKc.union hKc.inv)
  have hH : IsSigmaCompact (H : Set B) := by
    apply (isSigmaCompact_iUnion _ (fun n => (hcomp n).isSigmaCompact)).of_isClosed_subset isClosed_connectedComponent
    intro x hx
    have hm : x ∈ (Subgroup.closure K).toSubmonoid := hle hx
    rw [Subgroup.closure_toSubmonoid] at hm
    change x ∈ Submonoid.closure S at hm
    clear hx
    apply mem_iUnion.mpr
    induction hm using Submonoid.closure_induction with
    | mem x hx => exact ⟨1, by simpa using hx⟩
    | one => exact ⟨0, by simp⟩
    | mul a b _ _ ha hb => obtain ⟨i, hi⟩ := ha; obtain ⟨j, hj⟩ := hb; exact ⟨i+j, pow_add S i j ▸ Set.mul_mem_mul hi hj⟩
  haveI : SigmaCompactSpace B := by
    let r := Function.surjInv (QuotientGroup.mk_surjective (s := H))
    have he : (⋃ q, (fun x => r q * x) '' (H : Set B)) = univ := by
      apply eq_univ_of_forall
      intro x
      refine mem_iUnion.mpr ⟨QuotientGroup.mk x, (r (QuotientGroup.mk x))⁻¹ * x, ?_, by simp⟩
      apply QuotientGroup.eq.mp
      exact Function.rightInverse_surjInv _ _
    apply isSigmaCompact_univ_iff.mp
    rw [← he]
    exact isSigmaCompact_iUnion _ fun q => hH.image (continuous_const.mul continuous_id)
  have ho := ψ.isOpenMap_of_sigmaCompact hs hc _ (isOpen_connectedComponent (x := (1 : B)))
  let M := H.map ψ
  have hmo : IsOpen (M : Set C) := ho
  exact (IsClopen.eq_univ ⟨M.isClosed_of_isOpen hmo, hmo⟩ ⟨1, M.one_mem⟩)
