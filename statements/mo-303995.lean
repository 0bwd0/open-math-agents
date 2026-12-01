import Mathlib
/-! # Lifting clopen subsets
https://mathoverflow.net/questions/303995

A sufficient extra condition for both lifts is that the first closed set is open.
-/
namespace OMA.S_mo_303995
open Set

def Lifts {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ L : Set A, IsClopen L → ∃ H : Set X, IsClopen H ∧ (Subtype.val ⁻¹' H : Set A) = L

theorem main : ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] [T0Space X]
    (Y Z : Set X), IsClosed Y → IsClosed Z → Lifts Y → Lifts Z →
    IsOpen Y → Lifts (Y ∩ Z) ∧ Lifts (Y ∪ Z) := by sorry
end OMA.S_mo_303995
