import Mathlib

/-! # Multiple integral with diagonal constraint (short-range)
https://mathoverflow.net/questions/426874 -/
namespace OMA.S_mo_426874
open MeasureTheory Set

def region (n : ℕ) (δ : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ Icc 0 1) ∧ ∀ i, ∃ j ≠ i, |x i - x j| < δ}

noncomputable def weight (n : ℕ) (ε δ b : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, (δ / min (max ε |x i - x j|) δ) ^ b

theorem main : ∀ b : ℝ, 0 < b → b < 1 → ∃ c k : ℝ, 0 < c ∧ 0 < k ∧
    ∃ a : ℝ, 0 ≤ a ∧ ∀ (n : ℕ), 2 ≤ n → ∀ ε δ : ℝ, 0 < ε → ε < δ → δ < 1 →
      (∫⁻ x in region n δ, ENNReal.ofReal (weight n ε δ b x)) ≤
        ENNReal.ofReal (c ^ n * δ ^ (k * n) * ε ^ (-a)) := by sorry
end OMA.S_mo_426874
