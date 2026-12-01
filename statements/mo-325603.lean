import Mathlib

/-!
# A Bell-type bound for local correlation matrices

For the finite probability-space case of the question, every local correlation
matrix obeys the CHSH bound |C₀₀+C₀₁+C₁₀-C₁₁| ≤ 2. The variables may take
any values in [-1,1], and the probability weights are arbitrary. This is a
necessary condition, not a full characterization.

Source: https://mathoverflow.net/questions/325603
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_325603

theorem main : ∀ (Ω : Type) [Fintype Ω] (w a₀ a₁ b₀ b₁ : Ω → ℝ),
  (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
  (∀ i, |a₀ i| ≤ 1 ∧ |a₁ i| ≤ 1 ∧ |b₀ i| ≤ 1 ∧ |b₁ i| ≤ 1) →
  |∑ i, w i * (a₀ i*b₀ i + a₀ i*b₁ i + a₁ i*b₀ i - a₁ i*b₁ i)| ≤ 2 := by sorry

end OMA.S_mo_325603