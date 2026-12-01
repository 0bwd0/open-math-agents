import Mathlib

/-!
# Estimates for solution to linear elliptic equations
[Source](https://mathoverflow.net/questions/473972)
-/

namespace OMA.S_mo_473972

open MeasureTheory

noncomputable def divergence {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (fderiv ℝ F x (EuclideanSpace.single i 1)) i

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (lam Lam : ℝ), 0 < lam → lam ≤ Lam →
    ∀ (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ v w, inner ℝ (A v) w = inner ℝ v (A w)) →
      (∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ (A v) v ∧ inner ℝ (A v) v ≤ Lam * ‖v‖ ^ 2) →
    ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) u →
      (∀ x, divergence (fun y => A (gradient u y)) x = 0) →
      0 ≤ ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        inner ℝ (A (gradient u x)) (x : EuclideanSpace ℝ (Fin n)) *
        inner ℝ (Lam • gradient u x - A (gradient u x)) (x : EuclideanSpace ℝ (Fin n))
        ∂(volume.toSphere) := by
  sorry

end OMA.S_mo_473972
