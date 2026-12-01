import OMAStatements.S_mo_313581
import Mathlib

open CategoryTheory TopCat TopologicalSpace Opposite Limits

universe u

namespace OMA.P_mo_313581

private def constFromRPrelocal {X R : Type u} [TopologicalSpace X] [CommRing R]
    (S : X → Submonoid R) :
    TopCat.PrelocalPredicate (fun x : TopCat.of X => Localization (S x)) where
  pred {_} f := ∃ a : R, ∀ x, f x = algebraMap R (Localization (S x.1)) a
  res {_ _} i _ := fun ⟨a, ha⟩ => ⟨a, fun x => ha ⟨x.1, i.le x.2⟩⟩

private def constFromRLocal {X R : Type u} [TopologicalSpace X] [CommRing R]
    (S : X → Submonoid R) :
    TopCat.LocalPredicate (fun x : TopCat.of X => Localization (S x)) :=
  (constFromRPrelocal S).sheafify

private def sectionsSubring {X R : Type u} [TopologicalSpace X] [CommRing R]
    (S : X → Submonoid R) (U : Opens (TopCat.of X)) :
    Subring (∀ x : U, Localization (S x.1)) where
  carrier := { f | (constFromRLocal S).pred f }
  zero_mem' x := ⟨U, x.2, 𝟙 U, 0, fun _ => (map_zero _).symm⟩
  one_mem' x := ⟨U, x.2, 𝟙 U, 1, fun _ => (map_one _).symm⟩
  add_mem' {f g} hf hg x := by
    obtain ⟨V₁, hx₁, i₁, a₁, ha₁⟩ := hf x
    obtain ⟨V₂, hx₂, i₂, a₂, ha₂⟩ := hg x
    refine ⟨V₁ ⊓ V₂, ⟨hx₁, hx₂⟩, homOfLE (le_trans inf_le_left i₁.le), a₁ + a₂, fun y => ?_⟩
    exact (congrArg₂ (· + ·) (ha₁ ⟨y.1, y.2.1⟩) (ha₂ ⟨y.1, y.2.2⟩)).trans (map_add _ _ _).symm
  neg_mem' {f} hf x := by
    obtain ⟨V, hx, i, a, ha⟩ := hf x
    refine ⟨V, hx, i, -a, fun y => ?_⟩
    exact (congrArg Neg.neg (ha y)).trans (map_neg _ _).symm
  mul_mem' {f g} hf hg x := by
    obtain ⟨V₁, hx₁, i₁, a₁, ha₁⟩ := hf x
    obtain ⟨V₂, hx₂, i₂, a₂, ha₂⟩ := hg x
    refine ⟨V₁ ⊓ V₂, ⟨hx₁, hx₂⟩, homOfLE (le_trans inf_le_left i₁.le), a₁ * a₂, fun y => ?_⟩
    exact (congrArg₂ (· * ·) (ha₁ ⟨y.1, y.2.1⟩) (ha₂ ⟨y.1, y.2.2⟩)).trans (map_mul _ _ _).symm

private def ringPresheaf {X R : Type u} [TopologicalSpace X] [CommRing R]
    (S : X → Submonoid R) :
    TopCat.Presheaf CommRingCat.{u} (TopCat.of X) where
  obj U := CommRingCat.of (sectionsSubring S U.unop)
  map {_ _} i := CommRingCat.ofHom
    { toFun := fun f =>
        ⟨fun x => f.1 ⟨x.1, i.unop.le x.2⟩, (constFromRLocal S).res i.unop f.1 f.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private def forgetIso {X R : Type u} [TopologicalSpace X] [CommRing R]
    (S : X → Submonoid R) :
    (TopCat.subsheafToTypes (constFromRLocal S)).obj ≅
      ringPresheaf S ⋙ forget CommRingCat.{u} :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

private lemma ringPresheaf_isSheaf {X R : Type u} [TopologicalSpace X] [CommRing R]
    (S : X → Submonoid R) :
    (ringPresheaf S).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat.{u}) (ringPresheaf S)]
  exact TopCat.Presheaf.isSheaf_of_iso (forgetIso S)
    (TopCat.subsheafToTypes (constFromRLocal S)).property

private def ringSheaf {X R : Type u} [TopologicalSpace X] [CommRing R]
    (S : X → Submonoid R) :
    TopCat.Sheaf CommRingCat.{u} (TopCat.of X) :=
  ⟨ringPresheaf S, ringPresheaf_isSheaf S⟩

private def globalHom {X R : Type u} [TopologicalSpace X] [CommRing R]
    (S : X → Submonoid R) :
    CommRingCat.of R ⟶ (ringPresheaf S).obj (op ⊤) :=
  CommRingCat.ofHom
    { toFun := fun a =>
        ⟨fun x => algebraMap R (Localization (S x.1)) a,
          fun _ => ⟨⊤, trivial, 𝟙 ⊤, a, fun _ => rfl⟩⟩
      map_one' := Subtype.ext (funext fun _ => map_one _)
      map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul _ _ _)
      map_zero' := Subtype.ext (funext fun _ => map_zero _)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _) }

private def evalCocone {X R : Type u} [TopologicalSpace X] [CommRing R]
    (S : X → Submonoid R) (x : TopCat.of X) :
    Cocone ((OpenNhds.inclusion x).op ⋙ ringPresheaf S) where
  pt := CommRingCat.of (Localization (S x))
  ι :=
    { app := fun U => CommRingCat.ofHom
        { toFun := fun f => f.1 ⟨x, U.unop.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      naturality := fun _ _ _ => rfl }

private noncomputable def stalkEval {X R : Type u} [TopologicalSpace X] [CommRing R]
    (S : X → Submonoid R) (x : TopCat.of X) :
    (ringPresheaf S).stalk x ⟶ CommRingCat.of (Localization (S x)) :=
  colimit.desc ((OpenNhds.inclusion x).op ⋙ ringPresheaf S) (evalCocone S x)

private lemma stalkEval_germ {X R : Type u} [TopologicalSpace X] [CommRing R]
    (S : X → Submonoid R) (x : TopCat.of X) (U : Opens (TopCat.of X)) (hx : x ∈ U)
    (f : (ringPresheaf S).obj (op U)) :
    stalkEval S x ((ringPresheaf S).germ U x hx f) = f.1 ⟨x, hx⟩ := by
  have h := colimit.ι_desc (evalCocone S x) (op ⟨U, hx⟩)
  exact congrArg (fun g => g f) h

end OMA.P_mo_313581

theorem OMA.solution : type_of% @OMA.S_mo_313581.main := by
  intro X R _ _ S hclopen
  refine ⟨OMA.P_mo_313581.ringSheaf S, OMA.P_mo_313581.globalHom S,
    OMA.P_mo_313581.stalkEval S, fun x => ⟨?_, ?_, ?_⟩⟩
  · change Function.Injective (OMA.P_mo_313581.stalkEval S x).hom
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨U, hxU, f, rfl⟩ :=
      TopCat.Presheaf.exists_germ_eq (OMA.P_mo_313581.ringPresheaf S) t
    have hfx : f.1 ⟨x, hxU⟩ = 0 :=
      (OMA.P_mo_313581.stalkEval_germ S x U hxU f).symm.trans ht
    obtain ⟨V, hxV, iVU, a, ha⟩ := f.2 ⟨x, hxU⟩
    have ha0 : algebraMap R (Localization (S x)) a = 0 :=
      (ha ⟨x, hxV⟩).symm.trans hfx
    obtain ⟨W, hW_clopen, hxW, hW_zero⟩ := hclopen a x ha0
    let W' : Opens (TopCat.of X) := ⟨W, hW_clopen.isOpen⟩
    let O : Opens (TopCat.of X) := V ⊓ W'
    have hxO : x ∈ O := ⟨hxV, hxW⟩
    let iOU : O ⟶ U := homOfLE (le_trans inf_le_left iVU.le)
    have hres : (OMA.P_mo_313581.ringPresheaf S).map iOU.op f = 0 := by
      apply Subtype.ext
      funext y
      exact (ha ⟨y.1, y.2.1⟩).trans (hW_zero y.1 y.2.2)
    rw [← TopCat.Presheaf.germ_res_apply (OMA.P_mo_313581.ringPresheaf S) iOU x hxO f,
      hres, map_zero]
  · ext a
    exact OMA.P_mo_313581.stalkEval_germ S x ⊤ trivial (OMA.P_mo_313581.globalHom S a)
  · ext z
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨U, hxU, f, rfl⟩ :=
        TopCat.Presheaf.exists_germ_eq (OMA.P_mo_313581.ringPresheaf S) t
      obtain ⟨V, hxV, iVU, a, ha⟩ := f.2 ⟨x, hxU⟩
      exact ⟨a, ((OMA.P_mo_313581.stalkEval_germ S x U hxU f).trans (ha ⟨x, hxV⟩)).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(OMA.P_mo_313581.ringPresheaf S).germ ⊤ x trivial (OMA.P_mo_313581.globalHom S a),
        OMA.P_mo_313581.stalkEval_germ S x ⊤ trivial (OMA.P_mo_313581.globalHom S a)⟩
