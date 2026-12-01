import Mathlib

/-!
# Can a non-free monad have non-trivial "quine"?
[Source](https://mathoverflow.net/questions/441514)
-/

namespace OMA.S_mo_441514

open CategoryTheory

/-- The endofunctor on `Type` associated to a polynomial functor `P`. -/
def polyToFunctor (P : PFunctor.{0, 0}) : Type ⥤ Type where
  obj X := P.Obj X
  map f := TypeCat.ofHom (P.map f)
  map_id _ := by
    ext x
    exact P.id_map x
  map_comp f g := by
    ext x
    exact (P.map_map f g x).symm

/-- Syntax trees for the free monad `𝔪_P` on a polynomial functor `P`. -/
inductive FreeMonadTree (P : PFunctor.{0, 0}) (X : Type) : Type
  | leaf : X → FreeMonadTree P X
  | node : (a : P.A) → (P.B a → FreeMonadTree P X) → FreeMonadTree P X

/-- Functorial action of `FreeMonadTree P` on morphisms. -/
def FreeMonadTree.map {P : PFunctor.{0, 0}} {X Y : Type} (f : X → Y) :
    FreeMonadTree P X → FreeMonadTree P Y
  | .leaf x => .leaf (f x)
  | .node a g => .node a (fun b => FreeMonadTree.map f (g b))

/-- The underlying endofunctor of the free monad `𝔪_P` on a polynomial functor `P`. -/
def freeMonadFunctor (P : PFunctor.{0, 0}) : Type ⥤ Type where
  obj X := FreeMonadTree P X
  map f := TypeCat.ofHom (FreeMonadTree.map f)
  map_id X := by
    ext tr
    induction tr with
    | leaf x => rfl
    | node a g ih =>
      change FreeMonadTree.node a (fun b => FreeMonadTree.map (fun x : X => x) (g b)) =
        FreeMonadTree.node a g
      congr 1
      funext b
      exact ih b
  map_comp f g := by
    ext tr
    induction tr with
    | leaf x => rfl
    | node a h ih =>
      change FreeMonadTree.node a (fun b => FreeMonadTree.map (f ≫ g) (h b)) =
        FreeMonadTree.node a (fun b => FreeMonadTree.map g (FreeMonadTree.map f (h b)))
      congr 1
      funext b
      exact ih b

/-- The unit natural transformation `η_P : P ⟶ 𝔪_P` of the free-monad monad `𝔪`. -/
def etaFree (P : PFunctor.{0, 0}) : polyToFunctor P ⟶ freeMonadFunctor P where
  app X := TypeCat.ofHom fun (x : P.Obj X) =>
    FreeMonadTree.node x.1 (fun b => FreeMonadTree.leaf (x.2 b))
  naturality _ _ _ := rfl

/-- A polynomial monad on `Type` (i.e. a monad whose underlying endofunctor is polynomial). -/
structure PolyMonad where
  P : PFunctor.{0, 0}
  η : 𝟭 Type ⟶ polyToFunctor P
  μ : polyToFunctor P ⋙ polyToFunctor P ⟶ polyToFunctor P
  assoc : ∀ X, (polyToFunctor P).map (μ.app X) ≫ μ.app X = μ.app (P.Obj X) ≫ μ.app X
  left_unit : ∀ X, η.app (P.Obj X) ≫ μ.app X = 𝟙 (P.Obj X)
  right_unit : ∀ X, (polyToFunctor P).map (η.app X) ≫ μ.app X = 𝟙 (P.Obj X)

/-- Evaluation of `t`-syntax trees using the monad structure of `t`. -/
def PolyMonad.evalTree (t : PolyMonad) (X : Type) : FreeMonadTree t.P X → t.P.Obj X
  | .leaf x => t.η.app X x
  | .node a g => t.μ.app X ⟨a, fun b => t.evalTree X (g b)⟩

/-- The algebra structure map `α : 𝔪_t ⟶ t` of a polynomial monad `t`. -/
def PolyMonad.algebraMap (t : PolyMonad) : freeMonadFunctor t.P ⟶ polyToFunctor t.P where
  app X := TypeCat.ofHom (t.evalTree X)
  naturality X Y f := by
    ext tr
    induction tr with
    | leaf x =>
      exact congrArg (fun h => h x) (t.η.naturality f)
    | node a g ih =>
      have hμ := congrArg (fun h => h ⟨a, fun b => t.evalTree X (g b)⟩) (t.μ.naturality f)
      refine Eq.trans ?_ hμ
      change t.μ.app Y ⟨a, fun b => t.evalTree Y (FreeMonadTree.map f (g b))⟩ =
        t.μ.app Y ⟨a, fun b => t.P.map f (t.evalTree X (g b))⟩
      congr 1
      exact congrArg (Sigma.mk a) (funext ih)

/-- A natural transformation between endofunctors on `Type` is Cartesian if every naturality
square is a pullback. -/
def IsCartesianNatTrans {F G : Type ⥤ Type} (τ : F ⟶ G) : Prop :=
  ∀ ⦃X Y : Type⦄ (f : X ⟶ Y), IsPullback (τ.app X) (F.map f) (G.map f) (τ.app Y)

theorem main :
    ∃ (t : PolyMonad) (β : polyToFunctor t.P ⟶ freeMonadFunctor t.P),
      IsCartesianNatTrans t.η ∧
      IsCartesianNatTrans t.μ ∧
      β ≫ t.algebraMap = 𝟙 (polyToFunctor t.P) ∧
      β ≠ etaFree t.P ∧
      ∀ P : PFunctor.{0, 0}, IsEmpty (freeMonadFunctor P ≅ polyToFunctor t.P) := by
  sorry

end OMA.S_mo_441514
