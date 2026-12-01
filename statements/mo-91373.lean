import Mathlib

/-! # A non-distinct system of representative edges
https://mathoverflow.net/questions/91373
-/
namespace OMA.S_mo_91373

universe u v

def Compatible {V : Type u} (e d : Sym2 V) : Prop :=
  e = d ∨ ∀ x : V, x ∈ e → x ∉ d

def Represents {V : Type u} {I : Type v} (G : I → SimpleGraph V) : Prop :=
  ∃ f : I → Sym2 V, (∀ i, f i ∈ (G i).edgeSet) ∧ ∀ i j, Compatible (f i) (f j)

def Matching {V : Type u} (M : Set (Sym2 V)) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag) ∧ ∀ e ∈ M, ∀ d ∈ M, Compatible e d

noncomputable def pool (V : Type u) [Fintype V] : Finset (Finset (Sym2 V)) := by
  classical
  exact Finset.univ.filter fun M => Matching (M : Set (Sym2 V))

noncomputable def avoiding {V : Type u} {I : Type v} [Fintype V]
    (G : I → SimpleGraph V) (s : Finset I) : ℕ := by
  classical
  exact ((pool V).filter fun M => ∀ i ∈ s, ∀ e ∈ M, e ∉ (G i).edgeSet).card

theorem main : (∀ (V : Type u) (I : Type v) (G : I → SimpleGraph V),
    Represents G ↔ ∃ M, Matching M ∧ ∀ i, ∃ e ∈ M, e ∈ (G i).edgeSet) ∧
    (∀ (V : Type u) (I : Type v) [Fintype V] [Fintype I] (G : I → SimpleGraph V),
    Represents G ↔ 0 < ∑ s ∈ (Finset.univ : Finset I).powerset,
      (-1 : ℤ)^s.card * (avoiding G s : ℤ)) := by sorry

end OMA.S_mo_91373
