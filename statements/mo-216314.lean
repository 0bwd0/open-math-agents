import Mathlib

/-! # Does the D-property have universal objects?
https://mathoverflow.net/questions/216314
-/
namespace OMA.S_mo_216314

open Filter Topology

def IsDSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ N : X → Set X, (∀ x, N x ∈ 𝓝 x) →
    ∃ D : Set X, IsClosed D ∧ IsDiscrete D ∧ ∀ y, ∃ x ∈ D, y ∈ N x

theorem main : ∀ (X : Type) [TopologicalSpace X],
    ∃ (Y : Type) (_ : TopologicalSpace Y), IsDSpace Y ∧
      ∃ e : X → Y, Continuous e ∧ ∀ (Z : Type) [TopologicalSpace Z], IsDSpace Z →
        ∀ f : X → Z, Continuous f → ∃! g : Y → Z, Continuous g ∧ f = g ∘ e := by sorry

end OMA.S_mo_216314
