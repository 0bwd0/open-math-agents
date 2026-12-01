import Mathlib

/-! # Time integral of a diffusion
https://mathoverflow.net/questions/126478

A sufficient criterion, applicable more generally to continuous processes: along each path up to time one the volatility has a positive lower bound whose inverse square is integrable. -/
namespace OMA.S_mo_126478
open MeasureTheory Filter Set Topology Asymptotics
noncomputable def avg {Ω : Type*} (X : ℝ → Ω → ℝ) (σ : ℝ → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  t⁻¹ * ∫ s in (0 : ℝ)..t, σ (X s ω) ^ 2

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → ℝ) (σ : ℝ → ℝ) (x₀ : ℝ),
    Measurable (fun p : Ω × ℝ => X p.2 p.1) → (∀ᵐ ω ∂P, Continuous (fun s => X s ω)) →
    (∀ᵐ ω ∂P, X 0 ω = x₀) → Continuous σ → (∀ x, 0 ≤ σ x) → 0 < σ x₀ →
    (∃ β : ℝ, 1 < β ∧ β < 2 ∧ (fun t => ∫ ω, |σ (X t ω) - σ (X 0 ω)| ∂P) =o[𝓝[>] (0 : ℝ)] (fun t => t ^ β)) →
    (∃ b : Ω → ℝ, Integrable (fun ω => (b ω ^ 2)⁻¹) P ∧
      ∀ᵐ ω ∂P, 0 < b ω ∧ ∀ s ∈ Icc (0 : ℝ) 1, b ω ≤ σ (X s ω)) →
    (∀ t ∈ Ioc (0 : ℝ) 1, Integrable (fun ω => (avg X σ t ω)⁻¹) P) ∧
    Tendsto (fun t => ∫ ω, (avg X σ t ω)⁻¹ ∂P) (𝓝[>] 0) (𝓝 ((σ x₀ ^ 2)⁻¹)) := by sorry
end OMA.S_mo_126478
