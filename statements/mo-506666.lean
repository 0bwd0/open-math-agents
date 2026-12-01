import Mathlib

/-!
# Are there some obstructions for equipping a symmetric monoidal category with a trace structure?
[Source](https://mathoverflow.net/questions/506666)
-/

namespace OMA.S_mo_506666

open CategoryTheory MonoidalCategory BraidedCategory

universe u v

/-- A trace structure on a symmetric monoidal category in the sense of Joyal, Street, and Verity
(1996): a family of operations `tr : (A ⊗ X ⟶ B ⊗ X) → (A ⟶ B)` satisfying tightening (naturality
in `A` and `B`), sliding (dinaturality in `X`), vanishing (unit and tensor), superposing, and
yanking. -/
structure TraceStructure (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] where
  tr : ∀ {X A B : C}, (A ⊗ X ⟶ B ⊗ X) → (A ⟶ B)
  tightening_left : ∀ {X A A' B : C} (g : A' ⟶ A) (f : A ⊗ X ⟶ B ⊗ X),
    tr ((g ▷ X) ≫ f) = g ≫ tr f
  tightening_right : ∀ {X A B B' : C} (f : A ⊗ X ⟶ B ⊗ X) (h : B ⟶ B'),
    tr (f ≫ (h ▷ X)) = tr f ≫ h
  sliding : ∀ {X Y A B : C} (f : A ⊗ X ⟶ B ⊗ Y) (g : Y ⟶ X),
    tr (f ≫ (B ◁ g)) = tr ((A ◁ g) ≫ f)
  vanishing_unit : ∀ {A B : C} (f : A ⊗ 𝟙_ C ⟶ B ⊗ 𝟙_ C),
    tr f = (ρ_ A).inv ≫ f ≫ (ρ_ B).hom
  vanishing_tensor : ∀ {X Y A B : C} (f : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y)),
    tr f = tr (tr ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv))
  superposing : ∀ {X A B C' D : C} (g : C' ⟶ D) (f : A ⊗ X ⟶ B ⊗ X),
    g ⊗ₘ tr f = tr ((α_ C' A X).hom ≫ (g ⊗ₘ f) ≫ (α_ D B X).inv)
  yanking : ∀ (X : C), tr (β_ X X).hom = 𝟙 X

/-- Not every symmetric monoidal category admits a trace structure. In particular, any Cartesian
symmetric monoidal category equipped with a trace structure satisfies the fixed-point obstruction:
every endomorphism `g : X ⟶ X` admits a fixed point `x : 𝟙_ C ⟶ X` with `x ≫ g = x`. -/
theorem main :
    (¬ ∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C],
      Nonempty (TraceStructure C)) ∧
    (∀ (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] [SymmetricCategory C],
      Nonempty (TraceStructure C) →
      ∀ (X : C) (g : X ⟶ X), ∃ x : 𝟙_ C ⟶ X, x ≫ g = x) := by
  sorry

end OMA.S_mo_506666
