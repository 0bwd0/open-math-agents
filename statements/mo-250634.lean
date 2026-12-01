import Mathlib

/-! # Uniform bounds on Weyl equidistribution theorem?
https://mathoverflow.net/questions/250634

The full-measure version: a rate may depend on the observable, but not on the irrational angle or starting point (up to null sets).
-/
namespace OMA.S_mo_250634
open MeasureTheory Filter Set
open scoped Topology

theorem main : ∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Icc 0 1)) →
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ N : ℕ, 0 < N →
      ∀ᵐ θ ∂volume.restrict (Icc (0 : ℝ) 1), Irrational θ →
        ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
          |(∑ n ∈ Finset.range N, f (Int.fract (x + n * θ))) / N -
            ∫ t in Icc (0 : ℝ) 1, f t| ≤ r N := by sorry
end OMA.S_mo_250634
