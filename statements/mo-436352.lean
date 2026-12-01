import Mathlib
/-! # Brouwer fixed point theorem for non-Hausdorff spaces
https://mathoverflow.net/questions/436352 -/
namespace OMA.S_mo_436352
universe u v

def AbsoluteExtensorNormal (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (Y : Type v) [TopologicalSpace Y] [NormalSpace Y] (A : Set Y), IsClosed A →
    ∀ g : A → X, Continuous g → ∃ G : Y → X, Continuous G ∧ ∀ a : A, G a = g a

theorem main : ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T0Space X],
    AbsoluteExtensorNormal.{u,v} X → ∀ f : X → X, Continuous f → ∃ x, f x = x := by sorry
end OMA.S_mo_436352
