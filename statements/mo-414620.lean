import Mathlib

open MeasureTheory

namespace OMA.S_mo_414620

/-- https://mathoverflow.net/questions/414620
If the reference measure gives a point zero mass, no nonempty family of
probability measures absolutely continuous with respect to it can be
closed under every affine transformation: a constant affine map produces
a point mass outside the family. The argument applies, in particular, to
nonatomic reference measures. -/
theorem main : ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure ν] (a : ℝ) (hμ : μ {a} = 0), ¬ (Measure.map (fun _ : ℝ => a) ν) ≪ μ := by
  sorry

end OMA.S_mo_414620
