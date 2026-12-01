import Mathlib

/-!
Source: https://mathoverflow.net/questions/359854
Formalization: AI-generated with Codex, submitted by @Genbox.

On a finite-measure space, if measurable approximants converge almost
 everywhere to f and converge in L² to g, then f=g almost everywhere. This is
the uniqueness step for the question, conditional on a.e. convergence of
the approximate identity; that convergence is not proved here.
-/

open MeasureTheory Filter
open scoped Topology

namespace OMA.S_mo_359854

theorem main : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (F : ℕ → ℝ → ℝ) (f g : ℝ → ℝ),
    (∀ n, AEStronglyMeasurable (F n) μ) → AEStronglyMeasurable g μ →
    (∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) →
    Tendsto (fun n => eLpNorm (F n - g) 2 μ) atTop (𝓝 0) →
    f =ᵐ[μ] g := by
  sorry

end OMA.S_mo_359854