import Mathlib

/-!
# Shrinking Group Actions
[Source](https://mathoverflow.net/questions/67489)
-/

namespace OMA.S_mo_67489

/-- The natural map `H \ Y → G \ X` induced by the inclusion `Y ↪ X` for a subgroup `H ≤ G`
and an `H`-invariant subset `Y` of a `G`-space `X`. -/
def naturalMap {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (Y : SubMulAction H X) :
    MulAction.orbitRel.Quotient H Y → MulAction.orbitRel.Quotient G X :=
  Quotient.lift (fun y : Y => Quotient.mk (MulAction.orbitRel G X) y.1) fun y₁ y₂ h => by
    rcases h with ⟨h, rfl⟩
    exact Quotient.sound ⟨(h : G), rfl⟩

theorem main :
    ∀ {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
      (H : Subgroup G) (Y : SubMulAction H X),
      (∀ x : X, ∃ g : G, g • x ∈ Y) →
      (∀ y : Y, ∀ g : G, g • (y : X) ∈ Y → ∃ h : H, (h : G) • (y : X) = g • (y : X)) →
      (IsHomeomorph (naturalMap H Y) ↔
        ∀ U : Set Y, IsOpen U → IsOpen {x : X | ∃ g : G, ∃ y ∈ U, g • (y : X) = x}) := by
  sorry

end OMA.S_mo_67489
