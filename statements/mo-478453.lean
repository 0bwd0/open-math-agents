import Mathlib

/-!
# Test probability distributions increasing in convex order on $\mathbb R^2$?
[Source](https://mathoverflow.net/questions/478453)
-/

namespace OMA.S_mo_478453

open MeasureTheory

noncomputable section

/-- A function on `ℝ × ℝ` has linear growth if `|f x| ≤ C * (1 + ‖x‖)` for some constant `C`. -/
def HasLinearGrowth (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : ℝ × ℝ, |f x| ≤ C * (1 + ‖x‖)

/-- Two measures on `ℝ × ℝ` are increasing in convex order if `∫ f dμ ≤ ∫ f dν` for every
convex function `f : ℝ × ℝ → ℝ` of linear growth. -/
def IncreasingInConvexOrder (μ ν : Measure (ℝ × ℝ)) : Prop :=
  ∀ f : ℝ × ℝ → ℝ, ConvexOn ℝ Set.univ f → HasLinearGrowth f →
    (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν

/-- Finite maximum of `n + 1` affine functions on `ℝ × ℝ` (a piecewise-linear convex test
function). -/
def piecewiseLinearMax (n : ℕ) (a b c : Fin (n + 1) → ℝ) (x : ℝ × ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => a i * x.1 + b i * x.2 + c i)

theorem main :
    ∀ (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      Integrable (fun x => ‖x‖) μ →
      Integrable (fun x => ‖x‖) ν →
      (IncreasingInConvexOrder μ ν ↔
        ∀ (n : ℕ) (a b c : Fin (n + 1) → ℝ),
          (∫ x, piecewiseLinearMax n a b c x ∂μ) ≤
            ∫ x, piecewiseLinearMax n a b c x ∂ν) := by
  sorry

end

end OMA.S_mo_478453
