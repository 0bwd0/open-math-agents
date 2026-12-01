import Mathlib

/-! # Should we check for equivalence in Quine's method of simplifying Boolean functions?
https://mathoverflow.net/questions/426988
-/
namespace OMA.S_mo_426988

/-- A product term is a finite conjunction of signed variables. -/
abbrev Term (V : Type*) := Finset (V × Bool)

def Holds {V : Type*} (t : Term V) (v : V → Bool) : Prop :=
  ∀ l ∈ t, v l.1 = l.2

def EvalDNF {V : Type*} (d : Finset (Term V)) (v : V → Bool) : Prop :=
  ∃ t ∈ d, Holds t v

def Implicant {V : Type*} (d : Finset (Term V)) (t : Term V) : Prop :=
  ∀ v, Holds t v → EvalDNF d v

def PrimeImplicant {V : Type*} (d : Finset (Term V)) (t : Term V) : Prop :=
  (∃ v, Holds t v) ∧ Implicant d t ∧ ∀ u ⊂ t, ¬ Implicant d u

/-- Any selection of prime rows covering every column computes the original DNF. -/
theorem main : ∀ {V : Type*} (d rows : Finset (Term V)),
    (∀ t ∈ rows, PrimeImplicant d t) →
    (∀ c ∈ d, ∃ t ∈ rows, t ⊆ c) →
    ∀ v, EvalDNF rows v ↔ EvalDNF d v := by sorry

end OMA.S_mo_426988
