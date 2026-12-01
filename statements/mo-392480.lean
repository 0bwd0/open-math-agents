import Mathlib

/-!
# On the property of a nonnegative stochastic process "attracted" near zero
[Source](https://mathoverflow.net/questions/392480)
-/

open MeasureTheory

namespace OMA.S_mo_392480

theorem main :
    (∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (ρ c : ℝ),
      0 < ρ → ρ < 1 → 0 < c →
      Adapted ℱ X →
      (∀ n, Integrable (X n) μ) →
      (∀ n ω, 0 ≤ X n ω) →
      (∀ n, μ[X (n + 1) | ℱ n] ≤ᵐ[μ] fun ω => ρ * X n ω + c) →
      ∀ (k : ℕ) (M : ℝ),
        ∫ ω in {ω | M ≤ X k ω}, X k ω ∂μ ≤
          ρ ^ k * (∫ ω, X 0 ω ∂μ) + c * (1 - ρ ^ k) / (1 - ρ)) ∧
    (∀ (ρ c x₀ : ℝ) (k : ℕ) (M : ℝ),
      0 < ρ → ρ < 1 → 0 < c → 0 ≤ x₀ → 1 ≤ k →
      ρ ^ k * x₀ + c * (1 - ρ ^ k) / (1 - ρ) ≤ M →
      ∃ (Ω : Type) (m : MeasurableSpace Ω) (μ : @Measure Ω m),
        letI : MeasurableSpace Ω := m
        IsProbabilityMeasure μ ∧
        ∃ (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ),
          Adapted ℱ X ∧
          (∀ n, Integrable (X n) μ) ∧
          (∀ n ω, 0 ≤ X n ω) ∧
          (∀ ω, X 0 ω = x₀) ∧
          (∀ n, μ[X (n + 1) | ℱ n] ≤ᵐ[μ] fun ω => ρ * X n ω + c) ∧
          ∫ ω in {ω | M ≤ X k ω}, X k ω ∂μ =
            ρ ^ k * x₀ + c * (1 - ρ ^ k) / (1 - ρ)) := by
  sorry

end OMA.S_mo_392480
