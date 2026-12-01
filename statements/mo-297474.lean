import Mathlib
/-! # Logarithm of L^p space
https://mathoverflow.net/questions/297474 -/
namespace OMA.S_mo_297474
open MeasureTheory Set
open scoped ENNReal
noncomputable def tail (μ : Measure ℝ) (g : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ in Ioi 0, μ {x | Real.log t < g x}
theorem main : ∀ (a b : ℝ), a < b → ∀ (f : ℝ → ℝ) (p : ℝ≥0∞),
    let μ := volume.restrict (Ioo a b)
    Measurable (fun x : Ioo a b => f x) → 1 ≤ p → p ≠ ∞ →
    (∀ m : ℝ, 0 < m → (MemLp (fun x => m ^ f x) p μ ↔
      tail μ (fun x => (p.toReal * Real.log m) * f x) < ∞)) ∧
    ((∀ m : ℝ, 0 < m → MemLp (fun x => m ^ f x) p μ) ↔
      ∀ n : ℕ, tail μ (fun x => (n : ℝ) * |f x|) < ∞) := by sorry
end OMA.S_mo_297474
