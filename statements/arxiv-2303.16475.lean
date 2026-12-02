import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Kunisky, https://arxiv.org/abs/2303.16475, Conjecture 1.14.
This concerns necklace character sums, not the minimum eigenvalue in Conjecture 1.9. -/

open scoped BigOperators

namespace OMA.S_arxiv_2303_16475

noncomputable def quadraticSign {p : ℕ} (x : ZMod p) : ℤ := by
  classical
  exact if x = 0 then 0 else if ∃ y : ZMod p, y * y = x then 1 else -1

noncomputable def necklace (p k : ℕ) [NeZero p] (Z : Fin k → Finset (ZMod p)) : ℤ :=
  ∑ x : Fin k → ZMod p,
    (∏ i : Fin k, quadraticSign (x (finRotate k i) - x i)) *
    (∏ i : Fin k, ∏ z ∈ Z i, quadraticSign (x i - z))

theorem main : ∀ a k : ℕ, 1 ≤ a → 1 ≤ k →
    ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ,
      P ≤ p → Nat.Prime p → p % 4 = 1 → ∀ [NeZero p],
      ∀ Z : Fin k → Finset (ZMod p),
        (∀ i, (Z i).Nonempty) → (Finset.univ.biUnion Z).card ≤ a →
        |(necklace p k Z : ℝ)| ≤ ε * (Real.sqrt (p : ℝ))^(k + 2) := by
  sorry

end OMA.S_arxiv_2303_16475
