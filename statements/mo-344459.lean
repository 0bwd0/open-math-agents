import Mathlib

/-! # Set operations over iterated function systems
https://mathoverflow.net/questions/344459
-/
namespace OMA.S_mo_344459

open Set

def IsIFS {X : Type*} [MetricSpace X] (F : Set (X → X)) : Prop :=
  F.Finite ∧ F.Nonempty ∧ ∀ f ∈ F, ∃ k : NNReal, ContractingWith k f

def Attractor {X : Type*} [MetricSpace X] (F : Set (X → X)) (A : Set X) : Prop :=
  IsCompact A ∧ A.Nonempty ∧ ∀ x, x ∈ A ↔ ∃ f ∈ F, ∃ y ∈ A, f y = x

theorem main : ∀ {X : Type*} [MetricSpace X] [CompleteSpace X]
    (F G : Set (X → X)) (A B C : Set X), IsIFS F → IsIFS G →
    Attractor F A → Attractor G B → Attractor (F ∪ G) C → A ∪ B ⊆ C := by sorry

end OMA.S_mo_344459
