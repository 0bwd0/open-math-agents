import Mathlib

/-!
# Skeletal topological groupoid
[Source](https://mathoverflow.net/questions/418590)
-/

namespace OMA.S_mo_418590

/-- A topological groupoid: a groupoid internal to the category of topological spaces. -/
structure TopGroupoid where
  Obj : Type
  Mor : Type
  topObj : TopologicalSpace Obj
  topMor : TopologicalSpace Mor
  src : Mor → Obj
  tgt : Mor → Obj
  id : Obj → Mor
  inv : Mor → Mor
  comp : {p : Mor × Mor // tgt p.1 = src p.2} → Mor
  src_id : ∀ x, src (id x) = x
  tgt_id : ∀ x, tgt (id x) = x
  src_comp : ∀ p, src (comp p) = src p.1.1
  tgt_comp : ∀ p, tgt (comp p) = tgt p.1.2
  id_comp : ∀ f, comp ⟨(id (src f), f), tgt_id (src f)⟩ = f
  comp_id : ∀ f, comp ⟨(f, id (tgt f)), (src_id (tgt f)).symm⟩ = f
  comp_assoc : ∀ (f g h : Mor) (hfg : tgt f = src g) (hgh : tgt g = src h),
    comp ⟨(comp ⟨(f, g), hfg⟩, h), (tgt_comp ⟨(f, g), hfg⟩).trans hgh⟩ =
      comp ⟨(f, comp ⟨(g, h), hgh⟩), hfg.trans (src_comp ⟨(g, h), hgh⟩).symm⟩
  src_inv : ∀ f, src (inv f) = tgt f
  tgt_inv : ∀ f, tgt (inv f) = src f
  inv_comp : ∀ f, comp ⟨(inv f, f), tgt_inv f⟩ = id (tgt f)
  comp_inv : ∀ f, comp ⟨(f, inv f), (src_inv f).symm⟩ = id (src f)
  continuous_src : @Continuous Mor Obj topMor topObj src
  continuous_tgt : @Continuous Mor Obj topMor topObj tgt
  continuous_id : @Continuous Obj Mor topObj topMor id
  continuous_inv : @Continuous Mor Mor topMor topMor inv
  continuous_comp :
    @Continuous {p : Mor × Mor // tgt p.1 = src p.2} Mor
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceProd _ _ topMor topMor))
      topMor comp

/-- Two objects in a topological groupoid are isomorphic if there is a morphism between them. -/
def TopGroupoid.IsIsoObj (G : TopGroupoid) (x y : G.Obj) : Prop :=
  ∃ f : G.Mor, G.src f = x ∧ G.tgt f = y

/-- A topological groupoid is skeletal if any two isomorphic objects are equal. -/
def TopGroupoid.IsSkeletal (G : TopGroupoid) : Prop :=
  ∀ x y : G.Obj, G.IsIsoObj x y → x = y

/-- A continuous functor between topological groupoids. -/
structure TopGroupoidFunctor (G H : TopGroupoid) where
  obj : G.Obj → H.Obj
  mor : G.Mor → H.Mor
  continuous_obj : @Continuous G.Obj H.Obj G.topObj H.topObj obj
  continuous_mor : @Continuous G.Mor H.Mor G.topMor H.topMor mor
  map_src : ∀ f, H.src (mor f) = obj (G.src f)
  map_tgt : ∀ f, H.tgt (mor f) = obj (G.tgt f)
  map_id : ∀ x, mor (G.id x) = H.id (obj x)
  map_comp : ∀ p : {p : G.Mor × G.Mor // G.tgt p.1 = G.src p.2},
    mor (G.comp p) =
      H.comp ⟨(mor p.1.1, mor p.1.2),
        (map_tgt p.1.1).trans ((congrArg obj p.2).trans (map_src p.1.2).symm)⟩

/-- The identity continuous functor on a topological groupoid. -/
def TopGroupoidFunctor.id (G : TopGroupoid) : TopGroupoidFunctor G G where
  obj := _root_.id
  mor := _root_.id
  continuous_obj := @continuous_id G.Obj G.topObj
  continuous_mor := @continuous_id G.Mor G.topMor
  map_src _ := rfl
  map_tgt _ := rfl
  map_id _ := rfl
  map_comp _ := rfl

/-- Composition of continuous functors (diagrammatic order: `F` followed by `E`). -/
def TopGroupoidFunctor.comp {G H K : TopGroupoid}
    (F : TopGroupoidFunctor G H) (E : TopGroupoidFunctor H K) : TopGroupoidFunctor G K where
  obj := E.obj ∘ F.obj
  mor := E.mor ∘ F.mor
  continuous_obj := @Continuous.comp _ _ _ G.topObj H.topObj K.topObj F.obj E.obj
    E.continuous_obj F.continuous_obj
  continuous_mor := @Continuous.comp _ _ _ G.topMor H.topMor K.topMor F.mor E.mor
    E.continuous_mor F.continuous_mor
  map_src f := (E.map_src (F.mor f)).trans (congrArg E.obj (F.map_src f))
  map_tgt f := (E.map_tgt (F.mor f)).trans (congrArg E.obj (F.map_tgt f))
  map_id x := (congrArg E.mor (F.map_id x)).trans (E.map_id (F.obj x))
  map_comp p := (congrArg E.mor (F.map_comp p)).trans (E.map_comp _)

/-- A continuous natural isomorphism between continuous functors of topological groupoids. -/
structure TopNatIso {G H : TopGroupoid} (F₁ F₂ : TopGroupoidFunctor G H) where
  app : G.Obj → H.Mor
  continuous_app : @Continuous G.Obj H.Mor G.topObj H.topMor app
  src_app : ∀ x, H.src (app x) = F₁.obj x
  tgt_app : ∀ x, H.tgt (app x) = F₂.obj x
  naturality : ∀ f : G.Mor,
    H.comp ⟨(F₁.mor f, app (G.tgt f)), (F₁.map_tgt f).trans (src_app (G.tgt f)).symm⟩ =
      H.comp ⟨(app (G.src f), F₂.mor f), (tgt_app (G.src f)).trans (F₂.map_src f).symm⟩

/-- An internal equivalence between topological groupoids. -/
structure TopGroupoidEquiv (G H : TopGroupoid) where
  toFun : TopGroupoidFunctor G H
  invFun : TopGroupoidFunctor H G
  unitIso : TopNatIso (toFun.comp invFun) (TopGroupoidFunctor.id G)
  counitIso : TopNatIso (invFun.comp toFun) (TopGroupoidFunctor.id H)

theorem main : ∀ (G : TopGroupoid),
    (∀ x y : G.Obj, G.IsIsoObj x y → @Inseparable G.Obj G.topObj x y) →
    ∃ (H : TopGroupoid), H.IsSkeletal ∧ Nonempty (TopGroupoidEquiv G H) := by
  sorry

end OMA.S_mo_418590
