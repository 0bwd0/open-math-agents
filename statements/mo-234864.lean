import Mathlib

/-!
# Additivity of Rényi entropy for independent finite distributions
For the question on entropy of subgraphs, independent finite distributions
have joint weights pᵢqⱼ and their Rényi entropy is the sum of the two
marginal entropies. We assume the two power sums are positive; this holds
for nonempty probability distributions at the usual positive orders.
Source: https://mathoverflow.net/questions/234864
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_234864
open scoped BigOperators

theorem main : ∀ (ι κ : Type*) [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (α : ℝ),
    α ≠ 1 → (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) →
    0 < ∑ i, Real.rpow (p i) α → 0 < ∑ j, Real.rpow (q j) α →
    (Real.log (∑ i, ∑ j, Real.rpow (p i*q j) α))/(1-α) =
    (Real.log (∑ i, Real.rpow (p i) α))/(1-α) +
    (Real.log (∑ j, Real.rpow (q j) α))/(1-α) := by sorry
end OMA.S_mo_234864