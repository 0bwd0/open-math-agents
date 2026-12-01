import OMAStatements.S_mo_457366

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_457366.main := by
  intro R _ _ r X hr n
  let W := (OMA.S_mo_457366.perfectComplexes R).trW
  let L : OMA.S_mo_457366.BoundedDerivedCategory R ⥤ OMA.S_mo_457366.SingularityCategory R := W.Q
  let : L.Linear R := Localization.functor_linear R L W
  let : L.EssSurj := Localization.essSurj L W
  let X₀ := L.objPreimage X
  let e : L.obj X₀ ≅ X := L.objObjPreimageIso X
  have h_id_iso : ∀ {A B : OMA.S_mo_457366.SingularityCategory R},
      (A ≅ B) → r • 𝟙 B = 0 → r • 𝟙 A = 0 := by
    intro A B eAB hB
    have h1 : eAB.hom ≫ (r • 𝟙 B) ≫ eAB.inv = r • 𝟙 A := by
      simp [Linear.smul_comp, Linear.comp_smul]
    rw [hB, Limits.zero_comp, Limits.comp_zero] at h1
    exact h1.symm
  have hX0_zero : r • 𝟙 (L.obj X₀) = 0 := h_id_iso e hr
  have hL_X0 : L.map (r • 𝟙 X₀) = 0 := by
    rwa [L.map_smul, L.map_id]
  have h_shift_L :
      (shiftFunctor (OMA.S_mo_457366.SingularityCategory R) n).map (L.map (r • 𝟙 X₀)) = 0 := by
    rw [hL_X0, Functor.map_zero]
  have h_nat : (L.commShiftIso n).inv.app X₀ ≫
      L.map ((shiftFunctor (OMA.S_mo_457366.BoundedDerivedCategory R) n).map (r • 𝟙 X₀)) =
      (shiftFunctor (OMA.S_mo_457366.SingularityCategory R) n).map (L.map (r • 𝟙 X₀)) ≫
      (L.commShiftIso n).inv.app X₀ :=
    ((L.commShiftIso n).inv.naturality (r • 𝟙 X₀)).symm
  have h_L_shift :
      L.map ((shiftFunctor (OMA.S_mo_457366.BoundedDerivedCategory R) n).map (r • 𝟙 X₀)) = 0 := by
    have h2 : L.map ((shiftFunctor (OMA.S_mo_457366.BoundedDerivedCategory R) n).map (r • 𝟙 X₀)) =
        (L.commShiftIso n).hom.app X₀ ≫
          (shiftFunctor (OMA.S_mo_457366.SingularityCategory R) n).map (L.map (r • 𝟙 X₀)) ≫
          (L.commShiftIso n).inv.app X₀ := by
      calc L.map ((shiftFunctor (OMA.S_mo_457366.BoundedDerivedCategory R) n).map (r • 𝟙 X₀))
          = (L.commShiftIso n).hom.app X₀ ≫
              (L.commShiftIso n).inv.app X₀ ≫
              L.map ((shiftFunctor (OMA.S_mo_457366.BoundedDerivedCategory R) n).map (r • 𝟙 X₀)) := by
            simp
        _ = (L.commShiftIso n).hom.app X₀ ≫
              ((shiftFunctor (OMA.S_mo_457366.SingularityCategory R) n).map (L.map (r • 𝟙 X₀)) ≫
                (L.commShiftIso n).inv.app X₀) := by
            rw [h_nat]
    rw [h_shift_L, Limits.zero_comp, Limits.comp_zero] at h2
    exact h2
  have h_smul_bdd : (shiftFunctor (OMA.S_mo_457366.BoundedDerivedCategory R) n).map (r • 𝟙 X₀) =
      r • 𝟙 ((shiftFunctor (OMA.S_mo_457366.BoundedDerivedCategory R) n).obj X₀) := by
    let ι := (DerivedCategory.TStructure.t (C := FGModuleCat R)).bounded.ι
    apply ι.map_injective
    have hnat : ι.map ((shiftFunctor (OMA.S_mo_457366.BoundedDerivedCategory R) n).map (r • 𝟙 X₀)) ≫
        (ι.commShiftIso n).hom.app X₀ =
        (ι.commShiftIso n).hom.app X₀ ≫
          (shiftFunctor (DerivedCategory (FGModuleCat R)) n).map (ι.map (r • 𝟙 X₀)) :=
      (ι.commShiftIso n).hom.naturality (r • 𝟙 X₀)
    have h1 := congrArg (· ≫ (ι.commShiftIso n).inv.app X₀) hnat
    simp only [Functor.comp_obj, Category.assoc, Iso.hom_inv_id_app, Category.comp_id] at h1
    rw [h1, ι.map_smul, Functor.map_smul, Linear.smul_comp, Linear.comp_smul, ι.map_smul,
      ι.map_id, (shiftFunctor (DerivedCategory (FGModuleCat R)) n).map_id, ι.map_id,
      Category.id_comp, Iso.hom_inv_id_app]
    rfl
  rw [h_smul_bdd, L.map_smul, L.map_id] at h_L_shift
  let e_shift : (shiftFunctor (OMA.S_mo_457366.SingularityCategory R) n).obj X ≅
      L.obj ((shiftFunctor (OMA.S_mo_457366.BoundedDerivedCategory R) n).obj X₀) :=
    (shiftFunctor (OMA.S_mo_457366.SingularityCategory R) n).mapIso e.symm ≪≫
      ((L.commShiftIso n).app X₀).symm
  exact h_id_iso e_shift h_L_shift
