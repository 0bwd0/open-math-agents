import Mathlib

/-! # When are the 3-colorings of vertex subsets uncorrelated?
https://mathoverflow.net/questions/389546

A sufficient condition: separate the two regions by independent buffer vertices,
each of which has at most one neighbor in each region. -/

namespace OMA.S_mo_389546

def Proper {V : Type*} (G : SimpleGraph V) (c : V → Fin 3) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y

def Induced {V : Type*} (G : SimpleGraph V) (S : Set V) (a : S → Fin 3) : Prop :=
  ∃ c : V → Fin 3, Proper G c ∧ ∀ x : S, c x = a x

theorem main : ∀ {V : Type*} (G : SimpleGraph V), (∃ c, Proper G c) →
    ∀ (A B L R : Set V), Disjoint A B → A ⊆ L → B ⊆ R → Disjoint L R →
    (∀ x ∈ L, ∀ y ∈ R, ¬ G.Adj x y) →
    (∀ x ∉ L ∪ R, ∀ y ∉ L ∪ R, ¬ G.Adj x y) →
    (∀ x ∉ L ∪ R, ({y | y ∈ L ∧ G.Adj x y} : Set V).Subsingleton) →
    (∀ x ∉ L ∪ R, ({y | y ∈ R ∧ G.Adj x y} : Set V).Subsingleton) →
    ∀ (a : A → Fin 3) (b : B → Fin 3), Induced G A a → Induced G B b →
      ∃ c : V → Fin 3, Proper G c ∧ (∀ x : A, c x = a x) ∧ (∀ y : B, c y = b y) := by sorry

end OMA.S_mo_389546
