import OMAStatements.S_mo_351559
import Mathlib

open CategoryTheory MonoidalCategory BraidedCategory

theorem OMA.solution : type_of% @OMA.S_mo_351559.main := by
  intro C _ _ _
  refine ⟨skeleton_skeletal C, ?_⟩
  let e : C ≌ Skeleton C := (skeletonEquivalence C).symm
  let m : MonoidalCategory (Skeleton C) := Monoidal.Transported.instMonoidalCategory e
  let b : BraidedCategory (Skeleton C) := Monoidal.Transported.instBraidedCategory e
  let hf : @Functor.Braided (Skeleton C) _ m b C _ _ _ (skeletonEquivalence C).functor :=
    (inferInstance : (Monoidal.equivalenceTransported e).inverse.Braided)
  let s : @SymmetricCategory (Skeleton C) _ m :=
    @SymmetricCategory.ofFaithful (Skeleton C) C _ _ m _ b _ (skeletonEquivalence C).functor hf _
  let _ := m
  let _ := s
  let _ : (skeletonEquivalence C).functor.Monoidal := hf.toMonoidal
  let _ : (skeletonEquivalence C).functor.Braided := hf
  let _ : (skeletonEquivalence C).inverse.Monoidal := (skeletonEquivalence C).inverseMonoidal
  have hism : (skeletonEquivalence C).IsMonoidal :=
    { leftAdjoint_ε := rfl
      leftAdjoint_μ := fun _ _ => rfl }
  let hi : (skeletonEquivalence C).inverse.Braided :=
    { toMonoidal := (skeletonEquivalence C).inverseMonoidal
      braided := by
        intro X Y
        let e0 := skeletonEquivalence C
        apply e0.functor.map_injective
        rw [← cancel_epi (Functor.LaxMonoidal.μ e0.functor (e0.inverse.obj X) (e0.inverse.obj Y))]
        rw [← cancel_mono (e0.counitIso.hom.app (Y ⊗ X))]
        have hmon : ∀ A B : C,
            Functor.LaxMonoidal.μ e0.functor (e0.inverse.obj A) (e0.inverse.obj B) ≫
              e0.functor.map (Functor.LaxMonoidal.μ e0.inverse A B) ≫
              e0.counitIso.hom.app (A ⊗ B) =
              e0.counitIso.hom.app A ⊗ₘ e0.counitIso.hom.app B := by
          intro A B
          have h := NatTrans.IsMonoidal.tensor (τ := e0.counitIso.hom) A B
          simpa [Functor.LaxMonoidal.comp_μ, Category.assoc] using h
        have hnat := e0.counitIso.hom.naturality (β_ X Y).hom
        have hbr := Functor.LaxBraided.braided (F := e0.functor) (e0.inverse.obj X) (e0.inverse.obj Y)
        calc
          (Functor.LaxMonoidal.μ e0.functor (e0.inverse.obj X) (e0.inverse.obj Y) ≫
              e0.functor.map (Functor.LaxMonoidal.μ e0.inverse X Y ≫ e0.inverse.map (β_ X Y).hom)) ≫
              e0.counitIso.hom.app (Y ⊗ X)
            = Functor.LaxMonoidal.μ e0.functor (e0.inverse.obj X) (e0.inverse.obj Y) ≫
                e0.functor.map (Functor.LaxMonoidal.μ e0.inverse X Y) ≫
                (e0.functor.map (e0.inverse.map (β_ X Y).hom) ≫ e0.counitIso.hom.app (Y ⊗ X)) := by
              simp [Functor.map_comp, Category.assoc]
          _ = (Functor.LaxMonoidal.μ e0.functor (e0.inverse.obj X) (e0.inverse.obj Y) ≫
                e0.functor.map (Functor.LaxMonoidal.μ e0.inverse X Y) ≫
                e0.counitIso.hom.app (X ⊗ Y)) ≫ (β_ X Y).hom := by
              have h' := congrArg (fun f =>
                Functor.LaxMonoidal.μ e0.functor (e0.inverse.obj X) (e0.inverse.obj Y) ≫
                e0.functor.map (Functor.LaxMonoidal.μ e0.inverse X Y) ≫ f) hnat
              simp only [Functor.comp_map, Functor.id_map, Category.assoc] at h' ⊢
              exact h'
          _ = (e0.counitIso.hom.app X ⊗ₘ e0.counitIso.hom.app Y) ≫ (β_ X Y).hom := by
              rw [hmon X Y]
          _ = (β_ (e0.functor.obj (e0.inverse.obj X)) (e0.functor.obj (e0.inverse.obj Y))).hom ≫
                (e0.counitIso.hom.app Y ⊗ₘ e0.counitIso.hom.app X) := by
              exact BraidedCategory.braiding_naturality
                (e0.counitIso.hom.app X) (e0.counitIso.hom.app Y)
          _ = (β_ (e0.functor.obj (e0.inverse.obj X)) (e0.functor.obj (e0.inverse.obj Y))).hom ≫
                Functor.LaxMonoidal.μ e0.functor (e0.inverse.obj Y) (e0.inverse.obj X) ≫
                e0.functor.map (Functor.LaxMonoidal.μ e0.inverse Y X) ≫
                e0.counitIso.hom.app (Y ⊗ X) := by
              rw [← hmon Y X]
          _ = Functor.LaxMonoidal.μ e0.functor (e0.inverse.obj X) (e0.inverse.obj Y) ≫
                e0.functor.map (β_ (e0.inverse.obj X) (e0.inverse.obj Y)).hom ≫
                e0.functor.map (Functor.LaxMonoidal.μ e0.inverse Y X) ≫
                e0.counitIso.hom.app (Y ⊗ X) := by
              rw [← Category.assoc, ← hbr, Category.assoc]
          _ = (Functor.LaxMonoidal.μ e0.functor (e0.inverse.obj X) (e0.inverse.obj Y) ≫
                e0.functor.map ((β_ (e0.inverse.obj X) (e0.inverse.obj Y)).hom ≫
                  Functor.LaxMonoidal.μ e0.inverse Y X)) ≫
                e0.counitIso.hom.app (Y ⊗ X) := by
              simp [Functor.map_comp, Category.assoc] }
  exact ⟨m, s, hf, hi, hism⟩
