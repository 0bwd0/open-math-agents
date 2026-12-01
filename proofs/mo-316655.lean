import OMAStatements.S_mo_316655
import Mathlib

open AlgebraicGeometry CategoryTheory OMA.S_mo_316655

theorem OMA.solution : type_of% @OMA.S_mo_316655.main := by
  intro X Y f ⟨hf_emb, hf_surj⟩
  constructor
  · rintro ⟨U, i, j, hi, hj, rfl⟩
    have hrange : Set.range (i ≫ j).base = j.base '' Set.range i.base := by
      ext y
      simp [Set.mem_range]
    rw [hrange]
    exact hi.1.isClosed_range.isLocallyClosed.image hj.base_open.isInducing
      hj.base_open.isOpen_range.isLocallyClosed
  · rintro ⟨V, Z, hV, hZ, hVZ⟩
    let V_open : TopologicalSpace.Opens Y.toTopCat := ⟨V, hV⟩
    let j : Y.restrict V_open.isOpenEmbedding ⟶ Y := Y.ofRestrict V_open.isOpenEmbedding
    have hj : LocallyRingedSpace.IsOpenImmersion j :=
      LocallyRingedSpace.IsOpenImmersion.ofRestrict Y V_open.isOpenEmbedding
    have hj_range : Set.range j.base = V := by
      ext y
      exact ⟨fun ⟨⟨u, hu⟩, h⟩ => h ▸ hu, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
    have hsub : Set.range f.base ⊆ Set.range j.base := by
      rw [hj_range, hVZ]
      exact Set.inter_subset_left
    let i : X ⟶ Y.restrict V_open.isOpenEmbedding :=
      LocallyRingedSpace.IsOpenImmersion.lift j f hsub
    have hij : i ≫ j = f := LocallyRingedSpace.IsOpenImmersion.lift_fac j f hsub
    refine ⟨Y.restrict V_open.isOpenEmbedding, i, j, ⟨?_, ?_⟩, hj, hij⟩
    · refine ⟨?_, ?_⟩
      · have hcomp : (j.base : _ → _) ∘ (i.base : _ → _) = f.base := by
          ext x
          exact congrArg (fun g : X ⟶ Y => g.base x) hij
        exact hj.base_open.isEmbedding.of_comp_iff.mp (hcomp.symm ▸ hf_emb)
      · have hirange : Set.range i.base = j.base ⁻¹' Set.range f.base :=
          LocallyRingedSpace.IsOpenImmersion.lift_range j f hsub
        rw [hirange, hVZ]
        have hpre : j.base ⁻¹' (V ∩ Z) = j.base ⁻¹' Z := by
          ext u
          simp only [Set.mem_preimage, Set.mem_inter_iff, and_iff_right_iff_imp]
          intro _
          rw [← hj_range]
          exact ⟨u, rfl⟩
        rw [hpre]
        exact hZ.preimage j.base.hom.continuous
    · intro x
      have h1 : (i ≫ j).stalkMap x =
          eqToHom (show Y.presheaf.stalk ((i ≫ j).base x) = Y.presheaf.stalk (f.base x) by
            rw [hij]) ≫ f.stalkMap x :=
        PresheafedSpace.stalkMap.congr_hom (i ≫ j).toHom f.toHom (congrArg (·.toHom) hij) x
      have hsurj : Function.Surjective ((i ≫ j).stalkMap x) := by
        rw [h1]
        exact (hf_surj x).comp (ConcreteCategory.bijective_of_isIso (eqToHom _)).2
      have hcomp : (i ≫ j).stalkMap x = j.stalkMap (i.base x) ≫ i.stalkMap x :=
        PresheafedSpace.stalkMap.comp i.toHom j.toHom x
      rw [hcomp] at hsurj
      exact Function.Surjective.of_comp hsurj
