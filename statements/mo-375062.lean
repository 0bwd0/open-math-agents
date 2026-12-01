import Mathlib

/-! # Convergence of the probability that hitting times being infinity
https://mathoverflow.net/questions/375062
-/
namespace OMA.S_mo_375062
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

def RCLL (x : ℝ≥0 → ℝ) : Prop :=
  (∀ t, ContinuousWithinAt x (Ici t) t) ∧
  ∀ t > 0, ∃ l : ℝ, Tendsto x (𝓝[<] t) (𝓝 l)

noncomputable def hit (x : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | x t ≤ 0})

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ≥0 → ℝ) (Y : ℕ → Ω → ℝ≥0 → ℝ),
    (∀ t, Measurable (fun ω => X ω t)) → (∀ n t, Measurable (fun ω => Y n ω t)) →
    (∀ᵐ ω ∂μ, RCLL (X ω) ∧ ∀ n, RCLL (Y n ω)) →
    MeasurableSet {ω | hit (X ω) = ∞} → (∀ n, MeasurableSet {ω | hit (Y n ω) = ∞}) →
    (∀ᵐ ω ∂μ, TendstoUniformly (fun n => Y n ω) (X ω) atTop) →
    (∀ᵐ ω ∂μ, (∃ t, X ω t < 0) ∨ ∃ ε > 0, ∀ t, ε ≤ X ω t) →
    Tendsto (fun n => μ {ω | hit (Y n ω) = ∞}) atTop (𝓝 (μ {ω | hit (X ω) = ∞})) := by
  sorry

end OMA.S_mo_375062
