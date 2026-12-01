import Mathlib
/-! # Characterization of critical point of an integral operator
https://mathoverflow.net/questions/478796
-/
namespace OMA.S_mo_478796
open MeasureTheory
 theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (K : Ω × Ω → ℝ) (f : Ω → ℝ), MemLp K 2 (μ.prod μ) → MemLp f 2 μ →
    MemLp (fun x => f x ^ 2) 2 μ →
    ∀ᵐ y ∂μ, (∀ h : Ω → ℝ, MemLp h 2 μ →
      Integrable (fun x => K (x,y) * f x * h x) μ ∧
      ∫ x, K (x,y) * f x * h x ∂μ = 0) ↔
      ∀ᵐ x ∂μ, f x = 0 ∨ K (x,y) = 0 := by sorry
end OMA.S_mo_478796
