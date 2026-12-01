import OMAStatements.S_mo_323458
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_323458.main := by
  intro G _ _ _ C _ hc ho Z _ hz
  let q := QuotientGroup.mk' Z
  let D := C.map q
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective Z
  have hcont : Continuous q := QuotientGroup.continuous_mk
  have : D.Normal := Subgroup.Normal.map inferInstance q hq
  letI : SeparatelyContinuousMul (G ⧸ Z) := {
    continuous_const_mul := by
      intro a
      obtain ⟨g, rfl⟩ := hq a
      apply (QuotientGroup.isQuotientMap_mk Z).continuous_iff.mpr
      change Continuous (fun x : G => q g * q x)
      simp only [← map_mul]
      exact hcont.comp (continuous_const_mul g)
    continuous_mul_const := by
      intro a
      obtain ⟨g, rfl⟩ := hq a
      apply (QuotientGroup.isQuotientMap_mk Z).continuous_iff.mpr
      change Continuous (fun x : G => q x * q g)
      simp only [← map_mul]
      exact hcont.comp (continuous_mul_const g) }
  refine ⟨D, inferInstance, ?_, ?_⟩
  · have hop : IsOpen (D : Set (G ⧸ Z)) := QuotientGroup.isOpenMap_coe _ ho
    have hcl : IsClopen (D : Set (G ⧸ Z)) := ⟨D.isClosed_of_isOpen hop, hop⟩
    apply Set.Subset.antisymm _ (hcl.connectedComponent_subset D.one_mem)
    apply IsConnected.subset_connectedComponent _ D.one_mem
    change IsConnected (q '' (C : Set G))
    rw [hc]
    exact isConnected_connectedComponent.image q hcont.continuousOn
  · let f := (QuotientGroup.mk' D).comp q
    have he : f.ker = C ⊔ Z := by
      change ((QuotientGroup.mk' D).ker.comap q) = _
      rw [QuotientGroup.ker_mk']
      change (C.map q).comap q = _
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
    let e := (QuotientGroup.quotientMulEquivOfEq he.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f ((QuotientGroup.mk'_surjective D).comp hq))
    exact ⟨e, fun g => rfl⟩
