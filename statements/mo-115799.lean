import Mathlib

/-! # Factoring objects in a category
https://mathoverflow.net/questions/115799

Sufficient condition: the objects and arrows have effective finite listings, with decidable equality. Search all pairs of legs, testing the binary product universal property. In the cartesian setting the unit is a terminal object. -/
namespace OMA.S_mo_115799
open CategoryTheory CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C]

structure Tables (C : Type u) [Category.{v} C] where
  objs : List C
  covers : ∀ A, A ∈ objs
  homs : (A B : C) → List (A ⟶ B)
  full : ∀ {A B} (f : A ⟶ B), f ∈ homs A B

structure Trial (X : C) where
  left : C
  right : C
  fst : X ⟶ left
  snd : X ⟶ right

def trials (t : Tables C) (X : C) : List (Trial X) :=
  t.objs.flatMap fun A => t.objs.flatMap fun B =>
    (t.homs X A).flatMap fun p => (t.homs X B).map fun q => ⟨A,B,p,q⟩

def Proper {X : C} (I : C) (s : Trial X) : Prop :=
  ¬ Nonempty (s.left ≅ I) ∧ ¬ Nonempty (s.right ≅ I) ∧
    ∀ (Y : C) (f : Y ⟶ s.left) (g : Y ⟶ s.right),
      ∃! h : Y ⟶ X, h ≫ s.fst = f ∧ h ≫ s.snd = g

def test (t : Tables C) {X : C} (I : C) (s : Trial X) [∀ A B : C, DecidableEq (A ⟶ B)] : Bool :=
  let nonunit := fun A => !(t.homs A I).any fun f => (t.homs I A).any fun g =>
    decide (f ≫ g = 𝟙 A ∧ g ≫ f = 𝟙 I)
  nonunit s.left && nonunit s.right && t.objs.all fun Y => (t.homs Y s.left).all fun f =>
    (t.homs Y s.right).all fun g => (t.homs Y X).any fun h =>
      decide (h ≫ s.fst = f ∧ h ≫ s.snd = g) && (t.homs Y X).all fun k =>
        decide ((k ≫ s.fst = f ∧ k ≫ s.snd = g) → k = h)

def factor (t : Tables C) (I X : C) [∀ A B : C, DecidableEq (A ⟶ B)] : Option (Trial X) :=
  (trials t X).find? (fun s => test t I s)

theorem main : ∀ (C : Type u) [Category.{v} C] [∀ A B : C, DecidableEq (A ⟶ B)]
    (t : Tables C) (I : C) (_ : IsTerminal I) (X : C),
    (∀ s, factor t I X = some s → Proper I s) ∧
    (factor t I X = none ↔ ¬ ∃ s : Trial X, Proper I s) := by sorry
end OMA.S_mo_115799
