import Mathlib

open MeasureTheory Filter

namespace OMA.S_mo_249832

/-- https://mathoverflow.net/questions/249832
Almost-sure consistency plus a uniform deterministic bound on the
estimation errors implies L¹ consistency on a probability space. This is a
sufficient condition for any estimator, including an MLE, and does not
claim to derive consistency or boundedness from properties of the model. -/
theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (θ M : ℝ) (hX : ∀ n, AEStronglyMeasurable (X n) μ) (hbound : ∀ n, ∀ᵐ ω ∂μ, |X n ω - θ| ≤ M) (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (nhds θ)),
    Tendsto (fun n => ∫ ω, |X n ω - θ| ∂μ) atTop (nhds 0) := by
  sorry

end OMA.S_mo_249832
