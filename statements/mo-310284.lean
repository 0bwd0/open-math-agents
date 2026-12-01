import Mathlib

/-! # What restrictions on the form of an integral equation have a unique solution f=0?
https://mathoverflow.net/questions/310284

A sufficient condition on a real square-integrable-function kernel operator is
nonnegativity of its quadratic form. No small-norm bound is needed, so the
criterion applies in particular when the operator is not a contraction.
-/
namespace OMA.S_mo_310284
open MeasureTheory

noncomputable def kernelOp {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (K : D → D → ℝ) (f : D → ℝ) (x : D) : ℝ := ∫ y, K x y * f y ∂μ

theorem main : ∀ {D : Type*} [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] [BorelSpace D] (μ : Measure D) [IsFiniteMeasure μ]
    (K : D → D → ℝ), (∀ x, MemLp (K x) 2 μ) →
    (∀ g : D → ℝ, MemLp g 2 μ → MemLp (kernelOp μ K g) 2 μ) →
    (∀ g : D → ℝ, MemLp g 2 μ → 0 ≤ ∫ x, g x * kernelOp μ K g x ∂μ) →
    ∀ f : D → ℝ, MemLp f 2 μ → ((∀ x, f x + kernelOp μ K f x = 0) ↔ f = 0) := by sorry
end OMA.S_mo_310284
