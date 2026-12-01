import Mathlib

/-! A finite algebraic rearrangement of each right-hand summand in the Fishburn-number series question. This does not assert convergence or prove the infinite series identity.
Source: https://mathoverflow.net/questions/309193
Formalization: AI-generated with Codex, submitted by @Genbox. -/
namespace OMA.S_mo_309193
open scoped BigOperators
theorem main : ∀ (m : ℕ) (z t : ℝ),
  let q : ℕ → ℝ := fun i => 1 - (1 - t) ^ (i - 1) * (1 - z * t)
  (∑ j ∈ Finset.Icc 2 m, (1 - q j) * ∏ i ∈ (Finset.Icc 1 m).erase j, q i) =
    (∑ j ∈ Finset.Icc 2 m, ∏ i ∈ (Finset.Icc 1 m).erase j, q i) - (m - 1 : ℕ) * ∏ i ∈ Finset.Icc 1 m, q i := by sorry
end OMA.S_mo_309193