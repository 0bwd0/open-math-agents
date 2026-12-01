import Mathlib

/-! # Can approximately periodic functions be perturbed to periodic functions on a locally compact group?
https://mathoverflow.net/questions/230854

We state the result for real normed vector spaces, which include complex C*-algebras by restriction of scalars. -/
namespace OMA.S_mo_230854
open scoped BoundedContinuousFunction

theorem main : ∀ (G A : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (H : Subgroup G) [IsClosed (H : Set G)] [CompactSpace (G ⧸ H)]
    (ε : ℝ), 0 < ε → ∀ K : Set G, IsCompact K →
    ∃ δ : ℝ, 0 < δ ∧ ∃ K₁ : Set G, IsCompact K₁ ∧ ∃ K₂ : Set H, IsCompact K₂ ∧
    ∀ f₁ : G →ᵇ A, ‖f₁‖ ≤ 1 →
      (∀ g ∈ K₁, ∀ h ∈ K₂, ‖f₁ (g * (h : G)) - f₁ g‖ ≤ δ) →
      ∃ f₂ : G →ᵇ A, (∀ g : G, ∀ h : H, f₂ (g * (h : G)) = f₂ g) ∧
        ∀ g ∈ K, ‖f₂ g - f₁ g‖ ≤ ε := by sorry
end OMA.S_mo_230854
