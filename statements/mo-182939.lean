import Mathlib

/-!
# A 2×2 reciprocal-square permanent

For N = 2 in the question, the permanent of the matrix with entries
1/(zᵢ-wⱼ)² has the single-fraction form below, whenever all four
denominators are nonzero. This is the explicit two-variable special case.

Source: https://mathoverflow.net/questions/182939
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_182939

theorem main : ∀ z₁ z₂ w₁ w₂ : ℂ,
    z₁ - w₁ ≠ 0 → z₁ - w₂ ≠ 0 → z₂ - w₁ ≠ 0 → z₂ - w₂ ≠ 0 →
    1 / (z₁ - w₁) ^ 2 * (1 / (z₂ - w₂) ^ 2) +
      1 / (z₁ - w₂) ^ 2 * (1 / (z₂ - w₁) ^ 2) =
    ((z₁ - w₂) ^ 2 * (z₂ - w₁) ^ 2 + (z₁ - w₁) ^ 2 * (z₂ - w₂) ^ 2) /
      ((z₁ - w₁) * (z₂ - w₂) * (z₁ - w₂) * (z₂ - w₁)) ^ 2 := by sorry

end OMA.S_mo_182939