import Mathlib

namespace OMA.S_mo_368289

/-- The large-K case of the question, with Y empty: if K ≥ √N then every
    vector normalized for the uniform measure already satisfies the coordinate
    bound, so the hypothesis controls its actual normalized quadratic form.
    No claim is made for smaller K.
    Source: https://mathoverflow.net/questions/368289
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (n : ℕ) (K : ℝ), 0 < n → Real.sqrt n ≤ K →
    (∀ f : Fin n → ℝ, (∑ i, (f i)^2) = n → ∀ i, |f i| ≤ K) ∧
    (∀ (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ),
      (∀ f : Fin n → ℝ, (∑ i, (f i)^2) = n → (∀ i, |f i| ≤ K) →
        |(∑ i, f i * ∑ j, A i j * f j) / n| ≤ α) →
      ∀ f : Fin n → ℝ, (∑ i, (f i)^2) = n →
        |(∑ i, f i * ∑ j, A i j * f j) / n| ≤ α) := by
  sorry

end OMA.S_mo_368289