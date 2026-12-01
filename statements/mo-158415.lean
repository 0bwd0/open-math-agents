import Mathlib

/-! # On eigenvalues of the symmetric linear transformation related to a Lie algebra's representation

https://mathoverflow.net/questions/158415
-/
namespace OMA.S_mo_158415

open scoped BigOperators

theorem main : ∀ {L W : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (B : LinearMap.BilinForm ℝ L), B.IsSymm → B.Nondegenerate →
    (∀ x y z : L, B ⁅x,y⁆ z = B x ⁅y,z⁆) →
    ∀ (ρ : L →ₗ[ℝ] Module.End ℝ W),
    (∀ x y u, ρ ⁅x,y⁆ u = ρ x (ρ y u) - ρ y (ρ x u)) →
    (∀ x u v, inner ℝ (ρ x u) v = -inner ℝ u (ρ x v)) →
    ∀ {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ L),
    let H : Module.End ℝ W := ∑ i, (ρ (b i)).comp (ρ (b i))
    (∀ u v, inner ℝ (H u) v = inner ℝ u (H v)) ∧
      (∀ u, H u = 0 ↔ ∀ x, ρ x u = 0) ∧
      ∀ (μ : ℝ) (u : W), u ≠ 0 → H u = μ • u →
        μ ≤ 0 ∧ μ = -(∑ i, ‖ρ (b i) u‖ ^ 2) / ‖u‖ ^ 2 := by sorry

end OMA.S_mo_158415
