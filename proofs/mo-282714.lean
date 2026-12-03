import OMAStatements.S_mo_282714

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_282714.main := by
  intro C _ T ε δ hε₁ hε₂ hfrob
  let adj : T.toFunctor ⊣ T.toFunctor :=
    Adjunction.mkOfUnitCounit
      { unit := T.η ≫ δ
        counit := T.μ ≫ ε
        left_triangle := by
          ext X
          simp only [Functor.comp_obj, Functor.id_obj, NatTrans.comp_app, Functor.whiskerRight_app,
            Functor.whiskerLeft_app, Functor.associator_hom_app, Category.id_comp, Category.assoc,
            Functor.map_comp]
          have hnat : T.toFunctor.map (T.η.app X) ≫ δ.app (T.obj X) =
              δ.app X ≫ T.toFunctor.map (T.toFunctor.map (T.η.app X)) :=
            δ.naturality (T.η.app X)
          calc T.toFunctor.map (T.η.app X) ≫ T.toFunctor.map (δ.app X) ≫ T.μ.app (T.obj X) ≫ ε.app (T.obj X)
              = T.toFunctor.map (T.η.app X) ≫ (T.toFunctor.map (δ.app X) ≫ T.μ.app (T.obj X)) ≫ ε.app (T.obj X) := by
                simp only [Category.assoc]
            _ = T.toFunctor.map (T.η.app X) ≫ (δ.app (T.obj X) ≫ T.toFunctor.map (T.μ.app X)) ≫ ε.app (T.obj X) := by
                rw [hfrob X]
            _ = (T.toFunctor.map (T.η.app X) ≫ δ.app (T.obj X)) ≫ T.toFunctor.map (T.μ.app X) ≫ ε.app (T.obj X) := by
                simp only [Category.assoc]
            _ = δ.app X ≫ T.toFunctor.map (T.toFunctor.map (T.η.app X) ≫ T.μ.app X) ≫ ε.app (T.obj X) := by
                rw [hnat, Category.assoc, Functor.map_comp, Category.assoc]
            _ = δ.app X ≫ ε.app (T.obj X) := by
                rw [T.right_unit]
                simp
            _ = 𝟙 (T.obj X) := hε₁ X
        right_triangle := by
          ext X
          simp only [Functor.comp_obj, Functor.id_obj, NatTrans.comp_app, Functor.whiskerRight_app,
            Functor.whiskerLeft_app, Functor.associator_inv_app, Category.id_comp, Category.assoc,
            Functor.map_comp]
          have hnat : T.η.app (T.obj X) ≫ T.toFunctor.map (δ.app X) =
              δ.app X ≫ T.η.app (T.obj (T.obj X)) :=
            (T.η.naturality (δ.app X)).symm
          calc T.η.app (T.obj X) ≫ δ.app (T.obj X) ≫ T.toFunctor.map (T.μ.app X) ≫ T.toFunctor.map (ε.app X)
              = T.η.app (T.obj X) ≫ (δ.app (T.obj X) ≫ T.toFunctor.map (T.μ.app X)) ≫ T.toFunctor.map (ε.app X) := by
                simp only [Category.assoc]
            _ = T.η.app (T.obj X) ≫ (T.toFunctor.map (δ.app X) ≫ T.μ.app (T.obj X)) ≫ T.toFunctor.map (ε.app X) := by
                rw [← hfrob X]
            _ = (T.η.app (T.obj X) ≫ T.toFunctor.map (δ.app X)) ≫ T.μ.app (T.obj X) ≫ T.toFunctor.map (ε.app X) := by
                simp only [Category.assoc]
            _ = δ.app X ≫ (T.η.app (T.obj (T.obj X)) ≫ T.μ.app (T.obj X)) ≫ T.toFunctor.map (ε.app X) := by
                rw [hnat, Category.assoc, Category.assoc]
            _ = δ.app X ≫ T.toFunctor.map (ε.app X) := by
                rw [T.left_unit]
                simp
            _ = 𝟙 (T.obj X) := hε₂ X }
  have : T.toFunctor.IsRightAdjoint := adj.isRightAdjoint
  exact ⟨inferInstance, inferInstance⟩
