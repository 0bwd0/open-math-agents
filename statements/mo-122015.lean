import Mathlib
/-! # On the group actions on Hurwitz surfaces
https://mathoverflow.net/questions/122015

We use the triangle-cover description of a Hurwitz surface: the branch cycles of the regular cover of the sphere generate the deck group, have orders 2, 3, 7 and product one. Point stabilizers off the branch fibers are trivial; on those fibers they are conjugates of the corresponding inertia groups. -/
namespace OMA.S_mo_122015

theorem main : ∀ (G C : Type*) [Group G] [Finite G] [Nonempty C] [MulAction G C] [FaithfulSMul G C]
    (a b c : G), orderOf a = 2 → orderOf b = 3 → orderOf c = 7 → a * b * c = 1 →
    Subgroup.closure ({a,b,c} : Set G) = ⊤ →
    (∀ (x : C) (g : G), g • x = x → ∃ (u t : G) (k : ℤ), t ∈ ({a,b,c} : Set G) ∧ g = u * t ^ k * u⁻¹) →
    ∀ (N : Subgroup G) [N.Normal], N ≠ ⊤ → ∀ (g : G), g ∈ N → ∀ x : C, g • x = x → g = 1 := by sorry
end OMA.S_mo_122015
