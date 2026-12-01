import Mathlib
/-! # Covering/bracketing numbers of smooth-density distribution functions on the real line
https://mathoverflow.net/questions/424956 -/
namespace OMA.S_mo_424956
open Filter Topology
/-- Smooth density with sum of uniform derivative bounds at most one. -/
def InClass (m : ℕ) (F : ℝ → ℝ) : Prop :=
  Monotone F ∧ Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧
  ∃ f : ℝ → ℝ, (∀ x, HasDerivAt F (f x) x) ∧ ContDiff ℝ m f ∧
    ∃ b : ℕ → ℝ, (∀ j ≤ m, ∀ x, |iteratedDeriv j f x| ≤ b j) ∧
      ∑ j ∈ Finset.range (m+1), b j ≤ 1

theorem main : ∀ (m : ℕ) (ε : ℝ), 0 < ε → ε < 1/2 → ∀ N : ℕ,
    (¬ ∃ g : Fin N → ℝ → ℝ, ∀ F, InClass m F → ∃ i, ∀ x, |F x - g i x| ≤ ε) ∧
    (¬ ∃ l u : Fin N → ℝ → ℝ, (∀ i x, u i x - l i x ≤ ε) ∧
      ∀ F, InClass m F → ∃ i, ∀ x, l i x ≤ F x ∧ F x ≤ u i x) := by sorry
end OMA.S_mo_424956
