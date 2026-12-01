import Mathlib

/-! # Component Groups of Reductive Groups
https://mathoverflow.net/questions/323458

We work with geometric points. The group-theoretic argument only uses that translations are continuous and the identity component is an open normal subgroup (as in a finite-type algebraic group). The quotient carries the quotient topology.
-/
namespace OMA.S_mo_323458

theorem main : ∀ (G : Type*) [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
    (C : Subgroup G) [C.Normal] (_hc : (C : Set G) = connectedComponent 1)
    (_ho : IsOpen (C : Set G)) (Z : Subgroup G) [Z.Normal] (_hz : Z ≤ Subgroup.center G),
    ∃ D : Subgroup (G ⧸ Z), ∃ _ : D.Normal,
      (D : Set (G ⧸ Z)) = connectedComponent 1 ∧
      ∃ e : G ⧸ (C ⊔ Z) ≃* (G ⧸ Z) ⧸ D, ∀ g : G,
        e (QuotientGroup.mk' (C ⊔ Z) g) = QuotientGroup.mk' D (QuotientGroup.mk' Z g) := by sorry

end OMA.S_mo_323458
