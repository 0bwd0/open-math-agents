import OMAStatements.S_mo_409060
import Mathlib

open CategoryTheory OMA.S_mo_409060

universe u

private lemma grp_hom_heq {X Y : Type u} {g1 g1' : GrpObj X} {g2 g2' : GrpObj Y}
    (h1 : g1 = g1') (h2 : g2 = g2')
    (f : (@Grp.mk (Type u) _ _ X g1) ⟶ (@Grp.mk (Type u) _ _ Y g2))
    (f' : (@Grp.mk (Type u) _ _ X g1') ⟶ (@Grp.mk (Type u) _ _ Y g2'))
    (hf : f.hom.hom = f'.hom.hom) : f ≍ f' := by
  subst h1
  subst h2
  exact heq_of_eq (Grp.hom_ext f f' hf)

private lemma grpCat_hom_heq {X Y : Type u} {g1 g1' : Group X} {g2 g2' : Group Y}
    (h1 : g1 = g1') (h2 : g2 = g2')
    (f : (@GrpCat.of X g1) ⟶ (@GrpCat.of Y g2))
    (f' : (@GrpCat.of X g1') ⟶ (@GrpCat.of Y g2'))
    (hf : ∀ x, f x = f' x) : f ≍ f' := by
  subst h1
  subst h2
  exact heq_of_eq (GrpCat.ext hf)

private lemma grpType_comp_inverse_eq_id :
    GrpTypeEquivalenceGrp.functor.{u} ⋙ GrpTypeEquivalenceGrp.inverse.{u} = 𝟭 (Grp (Type u)) := by
  refine Functor.hext ?_ ?_
  · rintro ⟨X, grpX⟩
    exact congrArg (@Grp.mk (Type u) _ _ X) (GrpObj.ext _ _ (MonObj.ext _ _ rfl))
  · rintro ⟨X, grpX⟩ ⟨Y, grpY⟩ f
    exact grp_hom_heq
      (GrpObj.ext _ _ (MonObj.ext _ _ rfl))
      (GrpObj.ext _ _ (MonObj.ext _ _ rfl))
      _ _ rfl

private lemma inverse_comp_grpType_eq_id :
    GrpTypeEquivalenceGrp.inverse.{u} ⋙ GrpTypeEquivalenceGrp.functor.{u} = 𝟭 GrpCat.{u} := by
  refine Functor.hext ?_ ?_
  · intro G
    cases G
    exact congrArg (@GrpCat.of _) (Group.ext rfl)
  · intro G H f
    cases G
    cases H
    refine grpCat_hom_heq ?_ ?_
      ((GrpTypeEquivalenceGrp.inverse ⋙ GrpTypeEquivalenceGrp.functor).map f) ((𝟭 GrpCat).map f)
      (fun _ => rfl)
    · exact Group.ext rfl
    · exact Group.ext rfl

private noncomputable def grpTypeIsoGrpCat : Cat.of (Grp (Type u)) ≅ Cat.of GrpCat.{u} where
  hom := GrpTypeEquivalenceGrp.functor.toCatHom
  inv := GrpTypeEquivalenceGrp.inverse.toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    exact grpType_comp_inverse_eq_id
  inv_hom_id := by
    apply Cat.Hom.ext
    exact inverse_comp_grpType_eq_id

private def fromGrpCat : GrpCat.{u} ⥤ UnchosenInternalGrp.{u} where
  obj G :=
    { carrier := G.carrier
      prodObj := G.carrier × G.carrier
      fst := Prod.fst
      snd := Prod.snd
      isProd := Function.bijective_id
      termObj := PUnit
      isTerm := ⟨⟨PUnit.unit⟩, inferInstance⟩
      mul := fun p => p.1 * p.2
      one := fun _ => 1
      inv := Inv.inv
      mul_assoc := fun p q r s hp1 hp2 hr1 hs1 hs2 => by
        rw [hp1, hp2, hs1, hs2, hr1, mul_assoc]
      one_mul := fun _ p hp => by rw [hp, one_mul]
      mul_one := fun _ p hp => by rw [hp, mul_one]
      inv_mul := fun _ p hp => by rw [hp, inv_mul_cancel]
      mul_inv := fun _ p hp => by rw [hp, mul_inv_cancel] }
  map {G H} f :=
    { toFun := f.hom
      map_mul := fun p q h1 h2 => by
        dsimp at h1 h2 ⊢
        rw [h1, h2, map_mul]
      map_one := fun _ _ => map_one f.hom }

private lemma fromGrpCat_instGroup_eq (G : GrpCat.{u}) :
    (fromGrpCat.obj G).instGroup = G.str := by
  refine Group.ext (funext fun a => funext fun b => ?_)
  change ((Equiv.ofBijective _ (fromGrpCat.obj G).isProd).symm (a, b)).1 *
    ((Equiv.ofBijective _ (fromGrpCat.obj G).isProd).symm (a, b)).2 = G.str.mul a b
  have h : (Equiv.ofBijective _ (fromGrpCat.obj G).isProd).symm (a, b) = (a, b) := by
    apply (Equiv.ofBijective _ (fromGrpCat.obj G).isProd).injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h]
  rfl

private lemma fromGrpCat_toGrpCat_obj (G : GrpCat.{u}) :
    (fromGrpCat.{u} ⋙ UnchosenInternalGrp.toGrpCat.{u}).obj G = G := by
  cases G
  exact congrArg (@GrpCat.of _) (fromGrpCat_instGroup_eq _)

private lemma grpCat_eqToHom_apply {X : Type u} {g1 g2 : Group X} (h : g1 = g2) (x : X) :
    (eqToHom (congrArg (@GrpCat.of X) h)) x = x := by
  subst h
  rfl

private lemma eqToHom_fromGrpCat_toGrpCat_apply (G : GrpCat.{u})
    (x : (fromGrpCat.{u} ⋙ UnchosenInternalGrp.toGrpCat.{u}).obj G) :
    (eqToHom (fromGrpCat_toGrpCat_obj G)) x = x := by
  cases G with
  | mk X => exact grpCat_eqToHom_apply (fromGrpCat_instGroup_eq (@GrpCat.of X _)) x

private noncomputable def unchosenEquivalence : UnchosenInternalGrp.{u} ≌ GrpCat.{u} where
  functor := UnchosenInternalGrp.toGrpCat.{u}
  inverse := fromGrpCat.{u}
  unitIso := NatIso.ofComponents (fun A =>
    { hom :=
        { toFun := id
          map_mul := fun p q h1 h2 => by
            dsimp [fromGrpCat, UnchosenInternalGrp.toGrpCat, UnchosenInternalGrp.instGroup] at h1 h2 ⊢
            let e := Equiv.ofBijective _ A.isProd
            have hp : p = e.symm (q.1, q.2) := by
              apply e.injective
              rw [e.apply_symm_apply]
              exact Prod.ext h1.symm h2.symm
            exact congrArg A.mul hp
          map_one := fun t _ => by
            dsimp [fromGrpCat, UnchosenInternalGrp.toGrpCat, UnchosenInternalGrp.instGroup]
            exact congrArg A.one (A.isTerm.2.elim t (Classical.choice A.isTerm.1)) }
      inv :=
        { toFun := id
          map_mul := fun p q h1 h2 => by
            dsimp [fromGrpCat, UnchosenInternalGrp.toGrpCat, UnchosenInternalGrp.instGroup] at h1 h2 ⊢
            let e := Equiv.ofBijective _ A.isProd
            have hq : e.symm (p.1, p.2) = q := by
              apply e.injective
              rw [e.apply_symm_apply]
              exact Prod.ext h1.symm h2.symm
            exact congrArg A.mul hq
          map_one := fun _ s => by
            dsimp [fromGrpCat, UnchosenInternalGrp.toGrpCat, UnchosenInternalGrp.instGroup]
            exact congrArg A.one (A.isTerm.2.elim (Classical.choice A.isTerm.1) s) }
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ => rfl)
  counitIso := NatIso.ofComponents (fun G => eqToIso (fromGrpCat_toGrpCat_obj G)) (fun {G H} f => by
    ext x
    change (eqToHom (fromGrpCat_toGrpCat_obj H)) (f x) =
      f ((eqToHom (fromGrpCat_toGrpCat_obj G)) x)
    rw [eqToHom_fromGrpCat_toGrpCat_apply H (f x), eqToHom_fromGrpCat_toGrpCat_apply G x])
  functor_unitIso_comp := fun X => by
    ext x
    exact eqToHom_fromGrpCat_toGrpCat_apply (UnchosenInternalGrp.toGrpCat.obj X) x

private lemma fst_heq_of_eq {X Y : UnchosenInternalGrp.{u}} (h : X = Y) (p : X.prodObj) :
    X.fst p ≍ Y.fst (cast (congrArg UnchosenInternalGrp.prodObj h) p) := by
  subst h
  rfl

private lemma toGrpCat_not_injective :
    ¬ Function.Injective UnchosenInternalGrp.toGrpCat.{u}.obj := by
  intro hinj
  let G := ULift.{u} (Multiplicative (ZMod 2))
  let A1 : UnchosenInternalGrp.{u} := fromGrpCat.obj (GrpCat.of G)
  let A2 : UnchosenInternalGrp.{u} :=
    { carrier := G
      prodObj := G × G
      fst := Prod.snd
      snd := Prod.fst
      isProd := ⟨fun p q h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h),
        fun p => ⟨(p.2, p.1), rfl⟩⟩
      termObj := PUnit
      isTerm := ⟨⟨PUnit.unit⟩, inferInstance⟩
      mul := fun p => p.2 * p.1
      one := fun _ => 1
      inv := Inv.inv
      mul_assoc := fun p q r s hp1 hp2 hr1 hs1 hs2 => by
        rw [hp1, hp2, hs1, hs2, hr1, mul_assoc]
      one_mul := fun _ p hp => by rw [hp, one_mul]
      mul_one := fun _ p hp => by rw [hp, mul_one]
      inv_mul := fun _ p hp => by rw [hp, inv_mul_cancel]
      mul_inv := fun _ p hp => by rw [hp, mul_inv_cancel] }
  have hobj : UnchosenInternalGrp.toGrpCat.obj A1 = UnchosenInternalGrp.toGrpCat.obj A2 := by
    change @GrpCat.of G A1.instGroup = @GrpCat.of G A2.instGroup
    congr 1
    exact Group.ext (funext fun a => funext fun b => by
      change A1.mul ((Equiv.ofBijective _ A1.isProd).symm (a, b)) =
        A2.mul ((Equiv.ofBijective _ A2.isProd).symm (a, b))
      have h1 : (Equiv.ofBijective _ A1.isProd).symm (a, b) = (a, b) := by
        apply (Equiv.ofBijective _ A1.isProd).injective
        rw [Equiv.apply_symm_apply]
        rfl
      have h2 : (Equiv.ofBijective _ A2.isProd).symm (a, b) = (b, a) := by
        apply (Equiv.ofBijective _ A2.isProd).injective
        rw [Equiv.apply_symm_apply]
        rfl
      rw [h1, h2]
      rfl)
  have hA : A1 = A2 := hinj hobj
  let g : G := ULift.up (Multiplicative.ofAdd (1 : ZMod 2))
  have h1g : A1.fst (1, g) = A2.fst (1, g) := eq_of_heq (fst_heq_of_eq hA (1, g))
  have hne : (1 : G) ≠ g := by
    intro heq
    have h01 : (0 : ZMod 2) = 1 := congrArg (fun x : G => Multiplicative.toAdd x.down) heq
    exact zero_ne_one h01
  exact hne h1g

theorem OMA.solution : type_of% @OMA.S_mo_409060.main := by
  exact ⟨⟨grpTypeIsoGrpCat⟩, unchosenEquivalence.isEquivalence_functor, toGrpCat_not_injective⟩
