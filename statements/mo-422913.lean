import Mathlib

/-!
# What is the intersection of all maximal abelian subalgebras of a compact simple Lie algebra, containing a given element?
[Source](https://mathoverflow.net/questions/422913)
-/

namespace OMA.S_mo_422913

theorem main : ∀ (g : Type*) [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    [LieAlgebra.IsSimple ℝ g],
    (∀ y : g, y ≠ 0 → killingForm ℝ g y y < 0) →
    ∀ x : g,
      ⋂₀ { s : Set g | ∃ t : LieSubalgebra ℝ g,
        IsLieAbelian t ∧ (∀ u : LieSubalgebra ℝ g, IsLieAbelian u → t ≤ u → u = t) ∧
        x ∈ t ∧ (t : Set g) = s } =
      { y : g | ⁅x, y⁆ = 0 ∧ ∀ z : g, ⁅x, z⁆ = 0 → ⁅y, z⁆ = 0 } := by
  sorry

end OMA.S_mo_422913
