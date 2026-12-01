import Mathlib
/-! # Spans as binary relations: reflexivity, transitivity, and completeness?
https://mathoverflow.net/questions/243647 -/
namespace OMA.S_mo_243647
open CategoryTheory CategoryTheory.Limits
universe v u
variable {C : Type u} [Category.{v} C] {B R : C}

def ReflSpan (l r : R ⟶ B) : Prop := ∃ i : B ⟶ R, i ≫ l = 𝟙 B ∧ i ≫ r = 𝟙 B

def TransSpan (l r : R ⟶ B) : Prop := ∀ {X : C} (a b : X ⟶ R),
  a ≫ r = b ≫ l → ∃ c : X ⟶ R, c ≫ l = a ≫ l ∧ c ≫ r = b ≫ r

def Factors (l r : R ⟶ B) {X : C} (a b : X ⟶ B) : Prop :=
  ∃ h : X ⟶ R, h ≫ l = a ∧ h ≫ r = b

/-- For each pair, the restrictions over which one orientation has a witness are jointly epic. -/
def TotalSpan (l r : R ⟶ B) : Prop := ∀ {X : C} (a b : X ⟶ B) {Z : C} (s t : X ⟶ Z),
  (∀ {Y : C} (e : Y ⟶ X), (Factors l r (e ≫ a) (e ≫ b) ∨ Factors l r (e ≫ b) (e ≫ a)) → e ≫ s = e ≫ t) → s = t

def Rel {B R : Type u} (l r : R → B) (a b : B) : Prop := ∃ x, l x = a ∧ r x = b

theorem main :
  (∀ (C : Type u) [Category.{v} C] (B R : C) (l r : R ⟶ B) [HasPullback r l],
    TransSpan l r ↔ Factors l r (pullback.fst r l ≫ l) (pullback.snd r l ≫ r)) ∧
  (∀ (B R : Type u) (l r : R → B), let L := TypeCat.ofHom l; let D := TypeCat.ofHom r;
    (ReflSpan L D ↔ ∀ a, Rel l r a a) ∧
    (TransSpan L D ↔ ∀ a b c, Rel l r a b → Rel l r b c → Rel l r a c) ∧
    (TotalSpan L D ↔ ∀ a b, Rel l r a b ∨ Rel l r b a)) := by sorry
end OMA.S_mo_243647
