import Mathlib

/-! # Metric on the set of subsets of the rational primes
Source: https://mathoverflow.net/questions/179242 -/
namespace OMA.S_mo_179242
abbrev Pr := {p : ℕ // p.Prime}
noncomputable def weight (s : ℝ) (p : Pr) : ℝ := -Real.log (1 - (p.val : ℝ) ^ (-s))
noncomputable def d (s : ℝ) (P Q : Set Pr) : ℝ := ∑' p, ((P \ Q) ∪ (Q \ P)).indicator (weight s) p

theorem main : ∀ s : ℝ, 1 < s → (∀ P Q, 0 ≤ d s P Q) ∧ (∀ P Q, d s P Q = 0 ↔ P = Q) ∧ (∀ P Q, d s P Q = d s Q P) ∧ (∀ P Q R, d s P R ≤ d s P Q + d s Q R) := by sorry
end OMA.S_mo_179242
