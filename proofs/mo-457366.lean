import OMAStatements.S_mo_457366
import Mathlib

universe u

open CategoryTheory in
theorem OMA.shift_linear_aux_457366 (R : Type u) [CommRing R] [IsNoetherianRing R] (n : ℤ) :
    (shiftFunctor (OMA.S_mo_457366.BoundedDerivedCategory R) n).Linear R where
  map_smul {X Y} f r := by
    let ι := DerivedCategory.Bounded.ι (C := FGModuleCat.{u} R)
    apply ι.map_injective
    have key : ∀ g : X ⟶ Y, ι.map ((shiftFunctor _ n).map g) =
        (ι.commShiftIso n).hom.app X ≫ (shiftFunctor _ n).map (ι.map g) ≫
          (ι.commShiftIso n).inv.app Y := by
      intro g
      have hn := (ι.commShiftIso n).hom.naturality g
      simp only [Functor.comp_map] at hn
      rw [← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    rw [key]
    have h1 : ι.map (r • f) = r • ι.map f := rfl
    rw [h1, Functor.map_smul]
    have h2 : ι.map (r • (shiftFunctor _ n).map f) = r • ι.map ((shiftFunctor _ n).map f) := rfl
    rw [h2, key]
    simp

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_457366.main := by
  intro R _ _ r X h n
  have : ∀ m : ℤ, (shiftFunctor (OMA.S_mo_457366.BoundedDerivedCategory R) m).Linear R :=
    OMA.shift_linear_aux_457366 R
  have e : r • 𝟙 ((shiftFunctor (OMA.S_mo_457366.SingularityCategory R) n).obj X) =
      (shiftFunctor (OMA.S_mo_457366.SingularityCategory R) n).map (r • 𝟙 X) := by
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  rw [e, h, Functor.map_zero]

