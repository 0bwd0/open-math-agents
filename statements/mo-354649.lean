import Mathlib

/-! # A possible generalization of Solomonoff's theorem
https://mathoverflow.net/questions/354649 -/
namespace OMA.S_mo_354649
open scoped ENNReal

abbrev Word := List Bool

def TreeLaw (p : Word → ℝ) : Prop :=
  p [] = 1 ∧ (∀ x, 0 ≤ p x) ∧ ∀ x, p x = p (x ++ [false]) + p (x ++ [true])

noncomputable def loss (p q : Word → ℝ) (x : Word) : ℝ≥0∞ :=
  ENNReal.ofReal (p x * (p (x ++ [false]) / p x - q (x ++ [false]) / q x)^2)

theorem main : ∃ K : ℝ, 0 < K ∧ ∀ (p q : Word → ℝ), TreeLaw p → TreeLaw q →
    ∀ (T : Set Word) (c : ℝ), 0 < c → c ≤ 1 →
    (∀ x ∈ T, c * p x ≤ q x ∧ c * q x ≤ p x) →
    (∑' x : T, loss p q x) ≤ ENNReal.ofReal (K * (-Real.log c)) := by sorry
end OMA.S_mo_354649
