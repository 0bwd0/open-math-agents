import Mathlib

/-! # Non-singular rings which are Rickart
https://mathoverflow.net/questions/352357

A candidate is the right ACS condition: each element's right annihilator is essential in an idempotent-generated right ideal. Essentiality can be tested on nonzero cyclic subideals.
-/
namespace OMA.S_mo_352357

variable (R : Type*) [Ring R]

def rightAnn (a : R) : Set R := {x | a * x = 0}

def principal (e : R) : Set R := Set.range (fun r : R => e * r)

def essentialIn (I J : Set R) : Prop :=
  I ⊆ J ∧ ∀ x ∈ J, x ≠ 0 → ∃ r : R, x * r ≠ 0 ∧ x * r ∈ I

def rightNonsingular : Prop :=
  ∀ a : R, essentialIn R (rightAnn R a) Set.univ → a = 0

def rightACS : Prop :=
  ∀ a : R, ∃ e : R, e * e = e ∧ essentialIn R (rightAnn R a) (principal R e)

def rightRickart : Prop :=
  ∀ a : R, ∃ e : R, e * e = e ∧ rightAnn R a = principal R e

theorem main : ∀ (R : Type*) [Ring R], rightNonsingular R → (rightRickart R ↔ rightACS R) := by sorry

end OMA.S_mo_352357
