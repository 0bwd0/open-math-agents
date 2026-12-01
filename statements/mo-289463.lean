import Mathlib
/-! # Does rate of convergence in probability come from a metric?
https://mathoverflow.net/questions/289463 -/
namespace OMA.S_mo_289463
open MeasureTheory Filter Topology
open scoped ENNReal

def ProbConv {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → Ω →ₘ[μ] ℝ) (Y : Ω →ₘ[μ] ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → Tendsto (fun n => μ {ω | a < |X n ω - Y ω|}) atTop (𝓝 0)

def ProbRate {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → Ω →ₘ[μ] ℝ) (Y : Ω →ₘ[μ] ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ n, μ {ω | K * r n < |X n ω - Y ω|} < ε

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    ∃ m : MetricSpace (Ω →ₘ[μ] ℝ), ∀ (X : ℕ → Ω →ₘ[μ] ℝ) (Y : Ω →ₘ[μ] ℝ),
      (ProbConv X Y ↔ Tendsto (fun n => m.dist (X n) Y) atTop (𝓝 0)) ∧
      (ProbConv X Y → ∀ (r : ℕ → ℝ), (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
        (ProbRate X Y r ↔ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, m.dist (X n) Y ≤ C * r n)) := by sorry
end OMA.S_mo_289463
