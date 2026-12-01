import Mathlib

/-! # Proof of Karlin-Rubin's theorem: the strict cutoff question
https://mathoverflow.net/questions/259598

Use samples in the nonnegative orthant and the uniform density on the half-open interval
from zero to the parameter. The positive-support union is the cube with maximum below b.
-/
namespace OMA.S_mo_259598
open scoped NNReal ENNReal

noncomputable def maxObs {n : ℕ} (x : Fin (n+1) → ℝ≥0) : ℝ≥0 := Finset.univ.sup x

noncomputable def density {n : ℕ} (a : ℝ≥0) (x : Fin (n+1) → ℝ≥0) : ℝ≥0∞ :=
  if maxObs x < a then ((a : ℝ≥0∞) ^ (n+1))⁻¹ else 0

noncomputable def ratio {n : ℕ} (a b : ℝ≥0) (x : Fin (n+1) → ℝ≥0) : ℝ≥0∞ := density b x / density a x

theorem main : ∀ (n : ℕ) (a b : ℝ≥0), 0 < a → a < b →
    (∀ x y : Fin (n+1) → ℝ≥0, maxObs x ≤ maxObs y → maxObs y < b → ratio a b x ≤ ratio a b y) ∧
    ∀ k : ℝ≥0, 0 < k → k < b →
      ((∃ c : ℝ≥0∞, ∀ x : Fin (n+1) → ℝ≥0, maxObs x < b →
        (k ≤ maxObs x → c ≤ ratio a b x) ∧ (maxObs x < k → ratio a b x < c)) ↔ k = a) := by sorry

end OMA.S_mo_259598
