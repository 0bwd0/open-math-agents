import Mathlib

/-!
# when is the average of a function with Gaussian inputs bounded away from zero
[Source](https://mathoverflow.net/questions/273394)
-/

namespace OMA.S_mo_273394

/-- Expected value `μ(β) = E[g * φ(β * g)]` for `g ~ N(0, 1)`. -/
noncomputable def mu (φ : ℝ → ℝ) (β : ℝ) : ℝ :=
  ∫ x : ℝ, x * φ (β * x) ∂(ProbabilityTheory.gaussianReal 0 1)

theorem main :
    ∀ (φ : ℝ → ℝ),
      (Monotone φ ∨ Antitone φ) →
      (∃ a b : ℝ, φ a ≠ φ b) →
      ∀ (β : ℝ), 0 < β →
        MeasureTheory.Integrable (fun x : ℝ => x * φ (β * x))
          (ProbabilityTheory.gaussianReal 0 1) →
        0 < |mu φ β| := by
  sorry

end OMA.S_mo_273394
