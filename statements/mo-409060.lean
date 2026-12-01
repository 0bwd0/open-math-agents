import Mathlib

/-!
# Equivalence of category of internal groups and the category of groups
[Source](https://mathoverflow.net/questions/409060)
-/

namespace OMA.S_mo_409060

open CategoryTheory

universe u

/-- An internal group in `Type u` with unchosen binary product and terminal object. -/
structure UnchosenInternalGrp where
  carrier : Type u
  prodObj : Type u
  fst : prodObj → carrier
  snd : prodObj → carrier
  isProd : Function.Bijective (fun p : prodObj => (fst p, snd p))
  termObj : Type u
  isTerm : Nonempty termObj ∧ Subsingleton termObj
  mul : prodObj → carrier
  one : termObj → carrier
  inv : carrier → carrier
  mul_assoc : ∀ p q r s : prodObj,
    fst p = mul q → snd p = snd r → fst r = snd q → fst s = fst q → snd s = mul r →
    mul p = mul s
  one_mul : ∀ (t : termObj) (p : prodObj), fst p = one t → mul p = snd p
  mul_one : ∀ (t : termObj) (p : prodObj), snd p = one t → mul p = fst p
  inv_mul : ∀ (t : termObj) (p : prodObj), fst p = inv (snd p) → mul p = one t
  mul_inv : ∀ (t : termObj) (p : prodObj), snd p = inv (fst p) → mul p = one t

/-- A morphism of internal groups with unchosen products. -/
structure UnchosenInternalGrp.Hom (A B : UnchosenInternalGrp.{u}) where
  toFun : A.carrier → B.carrier
  map_mul : ∀ (p : A.prodObj) (q : B.prodObj),
    B.fst q = toFun (A.fst p) → B.snd q = toFun (A.snd p) →
    toFun (A.mul p) = B.mul q
  map_one : ∀ (t : A.termObj) (s : B.termObj), toFun (A.one t) = B.one s

instance : Category UnchosenInternalGrp.{u} where
  Hom := UnchosenInternalGrp.Hom
  id A :=
    { toFun := id
      map_mul := fun p q h1 h2 => by
        have hpq : p = q := A.isProd.1 (Prod.ext h1.symm h2.symm)
        subst hpq
        rfl
      map_one := fun t s => congrArg A.one (A.isTerm.2.elim t s) }
  comp {A B C} f g :=
    { toFun := g.toFun ∘ f.toFun
      map_mul := fun p r h1 h2 => by
        obtain ⟨q, hq⟩ := B.isProd.2 (f.toFun (A.fst p), f.toFun (A.snd p))
        have hq1 : B.fst q = f.toFun (A.fst p) := congrArg Prod.fst hq
        have hq2 : B.snd q = f.toFun (A.snd p) := congrArg Prod.snd hq
        exact (congrArg g.toFun (f.map_mul p q hq1 hq2)).trans
          (g.map_mul q r (h1.trans (congrArg g.toFun hq1.symm)) (h2.trans (congrArg g.toFun hq2.symm)))
      map_one := fun t u => by
        obtain ⟨s⟩ := B.isTerm.1
        exact (congrArg g.toFun (f.map_one t s)).trans (g.map_one s u) }

/-- The `Group` structure induced on the underlying type of an `UnchosenInternalGrp`. -/
noncomputable instance UnchosenInternalGrp.instGroup (A : UnchosenInternalGrp.{u}) :
    Group A.carrier :=
  let e := Equiv.ofBijective _ A.isProd
  let t0 := Classical.choice A.isTerm.1
  { mul := fun a b => A.mul (e.symm (a, b))
    one := A.one t0
    inv := A.inv
    mul_assoc := fun a b c => by
      have hf : ∀ x y, A.fst (e.symm (x, y)) = x := fun x y =>
        congrArg Prod.fst (e.apply_symm_apply (x, y))
      have hs : ∀ x y, A.snd (e.symm (x, y)) = y := fun x y =>
        congrArg Prod.snd (e.apply_symm_apply (x, y))
      refine A.mul_assoc
        (e.symm (A.mul (e.symm (a, b)), c))
        (e.symm (a, b))
        (e.symm (b, c))
        (e.symm (a, A.mul (e.symm (b, c)))) ?_ ?_ ?_ ?_ ?_
      · exact hf _ _
      · exact (hs _ _).trans (hs _ _).symm
      · exact (hf _ _).trans (hs _ _).symm
      · exact (hf _ _).trans (hf _ _).symm
      · exact hs _ _
    one_mul := fun a => by
      have hf : A.fst (e.symm (A.one t0, a)) = A.one t0 :=
        congrArg Prod.fst (e.apply_symm_apply (A.one t0, a))
      have hs : A.snd (e.symm (A.one t0, a)) = a :=
        congrArg Prod.snd (e.apply_symm_apply (A.one t0, a))
      exact (A.one_mul t0 _ hf).trans hs
    mul_one := fun a => by
      have hf : A.fst (e.symm (a, A.one t0)) = a :=
        congrArg Prod.fst (e.apply_symm_apply (a, A.one t0))
      have hs : A.snd (e.symm (a, A.one t0)) = A.one t0 :=
        congrArg Prod.snd (e.apply_symm_apply (a, A.one t0))
      exact (A.mul_one t0 _ hs).trans hf
    inv_mul_cancel := fun a => by
      have hf : A.fst (e.symm (A.inv a, a)) = A.inv a :=
        congrArg Prod.fst (e.apply_symm_apply (A.inv a, a))
      have hs : A.snd (e.symm (A.inv a, a)) = a :=
        congrArg Prod.snd (e.apply_symm_apply (A.inv a, a))
      exact A.inv_mul t0 _ (hf.trans (congrArg A.inv hs.symm)) }

/-- The canonical comparison functor from unchosen-product internal groups to `GrpCat`. -/
noncomputable def UnchosenInternalGrp.toGrpCat : UnchosenInternalGrp.{u} ⥤ GrpCat.{u} where
  obj A := @GrpCat.of A.carrier A.instGroup
  map {A B} f := @GrpCat.ofHom A.carrier B.carrier A.instGroup B.instGroup
    { toFun := f.toFun
      map_one' := f.map_one (Classical.choice A.isTerm.1) (Classical.choice B.isTerm.1)
      map_mul' := fun a b => by
        let eA := Equiv.ofBijective _ A.isProd
        let eB := Equiv.ofBijective _ B.isProd
        refine f.map_mul (eA.symm (a, b)) (eB.symm (f.toFun a, f.toFun b)) ?_ ?_
        · exact (congrArg Prod.fst (eB.apply_symm_apply (f.toFun a, f.toFun b))).trans
            (congrArg f.toFun (congrArg Prod.fst (eA.apply_symm_apply (a, b)))).symm
        · exact (congrArg Prod.snd (eB.apply_symm_apply (f.toFun a, f.toFun b))).trans
            (congrArg f.toFun (congrArg Prod.snd (eA.apply_symm_apply (a, b)))).symm }

theorem main :
    Nonempty (Cat.of (Grp (Type u)) ≅ Cat.of GrpCat.{u}) ∧
    UnchosenInternalGrp.toGrpCat.{u}.IsEquivalence ∧
    ¬ Function.Injective UnchosenInternalGrp.toGrpCat.{u}.obj := by
  sorry

end OMA.S_mo_409060
