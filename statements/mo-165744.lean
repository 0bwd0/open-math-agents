import Mathlib
/-! # Convex functions with non-singular Hessian measure are continuously differentiable?
https://mathoverflow.net/questions/165744

We use the line-slicing characterization of absolute continuity of the Hessian of a
convex function: in each direction the one-dimensional second derivative measure on
almost every parallel line is absolutely continuous. On an interval this says that
the first derivative exists and is absolutely continuous on compact subintervals.
The slice measures integrate to the directional distributional second derivative;
polarization recovers the mixed entries.
-/
namespace OMA.S_mo_165744
open Set MeasureTheory
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
def ACHessian {n : ℕ} (U : Set (Space n)) (f : Space n → ℝ) : Prop :=
  ∀ v : Space n, ∀ᵐ x ∂volume, ∀ a b : ℝ,
    (∀ t ∈ uIcc a b, x + t • v ∈ U) →
    (∀ t ∈ uIcc a b, DifferentiableAt ℝ (fun s : ℝ => f (x + s • v)) t) ∧
    AbsolutelyContinuousOnInterval (deriv (fun s : ℝ => f (x + s • v))) a b

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (U : Set (Space n)), IsOpen U → Convex ℝ U →
    U.Nonempty → ∀ f : Space n → ℝ, ConvexOn ℝ U f → ACHessian U f → ContDiffOn ℝ 1 f U := by sorry
end OMA.S_mo_165744
