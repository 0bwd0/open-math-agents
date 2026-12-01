import Mathlib

/-! Regularized linear vs. RKHS-regression
https://mathoverflow.net/questions/292843

Spectral filters of the two coefficient estimators on each kernel eigenspace.
-/
namespace OMA.S_mo_292843
open Matrix

noncomputable def rkhs {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (Y : Fin n → ℝ) :=
  (K + (r * n) • 1)⁻¹ *ᵥ Y

noncomputable def ridge {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (Y : Fin n → ℝ) :=
  (K.transpose * K + (r * n) • 1)⁻¹ *ᵥ (K.transpose *ᵥ Y)

theorem main : ∀ (n : ℕ), 0 < n → ∀ (K : Matrix (Fin n) (Fin n) ℝ), K.PosSemidef →
    ∀ (r : ℝ), 0 < r → ∀ (t : ℝ), 0 ≤ t → ∀ (Y : Fin n → ℝ), Y ≠ 0 → K *ᵥ Y = t • Y →
      rkhs K r Y = (1 / (t + r * n)) • Y ∧
      ridge K r Y = (t / (t^2 + r * n)) • Y ∧
      (rkhs K r Y = ridge K r Y ↔ t = 1) := by sorry
end OMA.S_mo_292843
