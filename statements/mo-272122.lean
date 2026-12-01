import Mathlib

namespace OMA.S_mo_272122

/-- The logarithmic kernel is bounded by two nearby power kernels: for
r,ε>0 and any real μ, |log r|/r^μ ≤ (r^ε+r^(−ε))/(ε r^μ).
This elementary estimate can support off-endpoint Hardy–Littlewood–Sobolev
arguments, but it does not establish the endpoint Lᵖ→Lᑫ inequality.

Source: https://mathoverflow.net/questions/272122
Formalization: The pointwise kernel bound. -/
theorem main : ∀ r ε μ : ℝ, 0 < r → 0 < ε →
    |Real.log r| / r^μ ≤ (r^ε + r^(-ε)) / (ε*r^μ) := by
  sorry

end OMA.S_mo_272122