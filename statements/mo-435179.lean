import Mathlib
/-! # Concrete description of DeMorganian open sets
https://mathoverflow.net/questions/435179
-/
namespace OMA.S_mo_435179
open Set
variable {X : Type*} [TopologicalSpace X]

def Regular (U : Set X) : Prop := IsOpen U ∧ interior (closure U) = U

def patch (U : Set X) : Set X := U ∪ (closure U)ᶜ

def patches : List (Set X) → Set X
  | [] => univ
  | U :: L => patch U ∩ patches L

def DMDense (D : Set X) : Prop := IsOpen D ∧ ∃ L : List (Set X), (∀ U ∈ L, Regular U) ∧ patches L ⊆ D

def DeMorganian (W : Set X) : Prop := IsOpen W ∧ ∀ V, IsOpen V → W ⊆ V → (∃ D, DMDense D ∧ W ∩ D = V ∩ D) → V = W

/-- No boundary of a regular open has relative interior in the closed complement. -/
theorem main : ∀ (X : Type*) [TopologicalSpace X] (W : Set X), IsOpen W →
  (DeMorganian W ↔ ∀ U : Set X, Regular U → closure (Wᶜ \ frontier U) = Wᶜ) := by sorry
end OMA.S_mo_435179
