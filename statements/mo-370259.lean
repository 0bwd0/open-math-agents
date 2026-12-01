import Mathlib

/-!
# Counting integral points in a rank-2 lattice
[Source](https://mathoverflow.net/questions/370259)
-/

namespace OMA.S_mo_370259

def gramDet {n : ℕ} (v₁ v₂ : Fin n → ℤ) : ℝ :=
  (∑ i : Fin n, (v₁ i : ℝ) ^ 2) * (∑ i : Fin n, (v₂ i : ℝ) ^ 2) -
    (∑ i : Fin n, (v₁ i : ℝ) * (v₂ i : ℝ)) ^ 2

def latticeSpan {n : ℕ} (v₁ v₂ : Fin n → ℤ) : Set (Fin n → ℤ) :=
  {x | ∃ a b : ℤ, x = a • v₁ + b • v₂}

def isPrimitive {n : ℕ} (x : Fin n → ℤ) : Prop :=
  ¬ ∃ (r : ℕ) (y : Fin n → ℤ), 2 ≤ r ∧ x = (r : ℤ) • y

def countedSet {n : ℕ} (v₁ v₂ : Fin n → ℤ) (R : Fin n → ℝ) : Set (Fin n → ℤ) :=
  {x ∈ latticeSpan v₁ v₂ | isPrimitive x ∧ ∀ i : Fin n, |(x i : ℝ)| ≤ R i}

theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (v₁ v₂ : Fin n → ℤ), 0 < gramDet v₁ v₂ →
        ∀ (R : Fin n → ℝ), (∀ i, 1 ≤ R i) →
          ((countedSet v₁ v₂ R).ncard : ℝ) ≤
            C₁ * ((∏ i : Fin n, R i) ^ ((2 : ℝ) / n) / Real.sqrt (gramDet v₁ v₂)) + C₂ := by
  sorry

end OMA.S_mo_370259
