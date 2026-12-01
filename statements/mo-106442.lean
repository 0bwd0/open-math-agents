import Mathlib

/-!
Title: Braidings and Isomorphism Classes in a Monoidal Category
Source: https://mathoverflow.net/questions/106442

Transport of a braid operator is independent of coordinates precisely when
it is invariant under the automorphisms of the source. Even invertible braid
operators in the cartesian monoidal category of types can fail this test.
-/
namespace OMA.S_mo_106442

open CategoryTheory CategoryTheory.MonoidalCategory
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

def braidRelation {X : C} (γ : X ⊗ X ⟶ X ⊗ X) : Prop :=
  let s₁ : (X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X := γ ⊗ₘ 𝟙 X
  let s₂ : (X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X :=
    (α_ X X X).hom ≫ (𝟙 X ⊗ₘ γ) ≫ (α_ X X X).inv
  s₁ ≫ s₂ ≫ s₁ = s₂ ≫ s₁ ≫ s₂

def transported {X Y : C} (γ : X ⊗ X ⟶ X ⊗ X) (f : X ≅ Y) :
    Y ⊗ Y ⟶ Y ⊗ Y :=
  (tensorIso f f).inv ≫ γ ≫ (tensorIso f f).hom

def automorphismInvariant {X : C} (γ : X ⊗ X ⟶ X ⊗ X) : Prop :=
  ∀ a : X ≅ X, transported γ a = γ

def transportIndependent {X : C} (γ : X ⊗ X ⟶ X ⊗ X) : Prop :=
  ∀ (Y : C) (f g : X ≅ Y), transported γ f = transported γ g

theorem main :
    (∀ {X : C} (γ : X ⊗ X ⟶ X ⊗ X), braidRelation γ →
      (transportIndependent γ ↔ automorphismInvariant γ)) ∧
    (∃ (X : Type) (γ : X ⊗ X ≅ X ⊗ X), braidRelation γ.hom ∧ ¬ transportIndependent γ.hom) := by
  sorry

end OMA.S_mo_106442
