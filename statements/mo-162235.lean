import Mathlib

open MeasureTheory

namespace OMA.S_mo_162235

/-- https://mathoverflow.net/questions/162235
Tonelli gives the Laplace Parseval interchange for nonnegative measurable
functions, even allowing infinite values: more generally, the two weighted
iterated integrals of any measurable symmetric nonnegative kernel agree on
an s-finite measure space. The Laplace kernel exp(−st) on the positive
half-line is an example. This does not cover conditional convergence or
signed data. -/
theorem main : ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) [SFinite μ] (f g : α → ENNReal) (K : α × α → ENNReal) (hf : Measurable f) (hg : Measurable g) (hK : Measurable K) (hsym : ∀ x y, K (x,y) = K (y,x)),
    (∫⁻ x, f x * (∫⁻ y, K (x,y) * g y ∂μ) ∂μ) =
      ∫⁻ y, g y * (∫⁻ x, K (y,x) * f x ∂μ) ∂μ := by
  sorry

end OMA.S_mo_162235
