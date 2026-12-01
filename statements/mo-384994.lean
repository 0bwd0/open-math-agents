import Mathlib

/-! # Equidimensional Morphism
Source: https://mathoverflow.net/questions/384994

Condition (3), expressed by density of each component image in a target
component, is equivalent to sending component generic points to component
generic points.
-/
namespace OMA.S_mo_384994
open AlgebraicGeometry CategoryTheory Set

theorem main : ∀ (X S : Scheme) (p : X ⟶ S),
    (∀ C ∈ irreducibleComponents X, ∃ D ∈ irreducibleComponents S,
      closure (p '' C) = D) ↔
    (∀ C ∈ irreducibleComponents X, ∀ x : X, IsGenericPoint x C →
      ∃ D ∈ irreducibleComponents S, IsGenericPoint (p x) D) := by sorry

end OMA.S_mo_384994
