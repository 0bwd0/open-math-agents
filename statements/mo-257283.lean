import Mathlib

/-!
# Convert non-convex function (norm of a norm) to convex
[Source](https://mathoverflow.net/questions/257283)
-/

namespace OMA.S_mo_257283

noncomputable def objective {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (c : ℝ)
    (x : EuclideanSpace ℂ (Fin N)) : ℝ :=
  |(∑ i : Fin M, ‖(A.mulVec x.ofLp) i‖) - c|

theorem main :
    ∀ {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (_hA : A ≠ 0)
      (b : ℝ) (_hb : 0 < b) (c : ℝ),
      let B : Set (EuclideanSpace ℂ (Fin N)) := Metric.closedBall 0 b
      (∃ g : EuclideanSpace ℂ (Fin N) → ℝ,
        ConvexOn ℝ B g ∧
        ∀ x ∈ B, IsMinOn g B x ↔ IsMinOn (objective A c) B x) ↔ c ≤ 0 := by
  sorry

end OMA.S_mo_257283
