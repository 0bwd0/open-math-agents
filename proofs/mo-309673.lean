import OMAStatements.S_mo_309673
import Mathlib

open AlgebraicGeometry CategoryTheory

private lemma algebraMap_stalk_functionField_injective
    (X : Scheme.{0}) [IsIntegral X] (x : X) :
    Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨U, hxU, f, rfl⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField] at ha
  have hf : f = 0 := X.germToFunctionField_injective U (by simpa using ha)
  subst hf
  exact map_zero _

private lemma isDominant_SpecMap_of_injective
    {R S : CommRingCat.{0}} (φ : R ⟶ S) (hφ : Function.Injective φ) :
    IsDominant (Spec.map φ) := by
  apply isDominant_of_of_appTop_injective
  have hnat := Scheme.ΓSpecIso_naturality φ
  have h1 : (Spec.map φ).appTop = (Scheme.ΓSpecIso R).hom ≫ φ ≫ (Scheme.ΓSpecIso S).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hnat
  rw [h1]
  intro a b hab
  have hab' : (Scheme.ΓSpecIso S).inv (φ ((Scheme.ΓSpecIso R).hom a)) =
      (Scheme.ΓSpecIso S).inv (φ ((Scheme.ΓSpecIso R).hom b)) := hab
  have h2 := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso S).inv).1 hab'
  have h3 := hφ h2
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).1 h3

theorem OMA.solution : type_of% @OMA.S_mo_309673.main := by
  intro X _ _ _ _ x y hy hsub
  have hinj_x : Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
    algebraMap_stalk_functionField_injective X x
  have h_ex : ∀ a : X.presheaf.stalk y, ∃ b : X.presheaf.stalk x,
      algebraMap (X.presheaf.stalk x) X.functionField b =
      algebraMap (X.presheaf.stalk y) X.functionField a := by
    intro a
    exact hsub ⟨a, rfl⟩
  choose g hg using h_ex
  let φ_hom : (X.presheaf.stalk y : Type 0) →+* (X.presheaf.stalk x : Type 0) :=
    { toFun := g
      map_one' := hinj_x (by rw [hg 1, map_one, map_one])
      map_mul' := fun a b => hinj_x (by rw [hg (a * b), map_mul, map_mul, hg a, hg b])
      map_zero' := hinj_x (by rw [hg 0, map_zero, map_zero])
      map_add' := fun a b => hinj_x (by rw [hg (a + b), map_add, map_add, hg a, hg b]) }
  let φ : X.presheaf.stalk y ⟶ X.presheaf.stalk x := CommRingCat.ofHom φ_hom
  have hcomp : φ ≫ X.presheaf.stalkSpecializes (genericPoint_specializes x) =
      X.presheaf.stalkSpecializes (genericPoint_specializes y) := by
    ext a
    exact hg a
  have : IsReduced (Spec (X.presheaf.stalk x)) :=
    isReduced_of_isAffine_isReduced (X := Spec (X.presheaf.stalk x))
  let ι : Spec X.functionField ⟶ Spec (X.presheaf.stalk x) :=
    Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x))
  have : IsDominant ι := isDominant_SpecMap_of_injective _ hinj_x
  have heq : X.fromSpecStalk x = Spec.map φ ≫ X.fromSpecStalk y := by
    apply ext_of_isDominant ι
    calc
      ι ≫ X.fromSpecStalk x = X.fromSpecStalk (genericPoint X) :=
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)
      _ = Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes y)) ≫
            X.fromSpecStalk y :=
        (Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes y)).symm
      _ = Spec.map (φ ≫ X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
            X.fromSpecStalk y := by
        rw [hcomp]
      _ = ι ≫ Spec.map φ ≫ X.fromSpecStalk y := by
        rw [Spec.map_comp, Category.assoc]
  have hx_mem : x ∈ Set.range (X.fromSpecStalk y) := by
    refine ⟨Spec.map φ (IsLocalRing.closedPoint (X.presheaf.stalk x)), ?_⟩
    have hpt := congrArg (fun f : Spec (X.presheaf.stalk x) ⟶ X =>
      f (IsLocalRing.closedPoint (X.presheaf.stalk x))) heq
    exact hpt.symm.trans Scheme.fromSpecStalk_closedPoint
  rw [Scheme.range_fromSpecStalk] at hx_mem
  exact hy (specializes_iff_mem_closure.mp hx_mem)
