import Mathlib

namespace OMA.S_mo_141191

/-- In dimension one for K=[−1,1], the stated normalization would give
1 ≤ E|g| = √(2/π), which is false. This identifies a normalization issue
before considering extensions. The formal statement verifies the numeric
inequality; the standard Gaussian absolute-moment identity is not proved
here.

Source: https://mathoverflow.net/questions/141191
Formalization: The explicit numerical obstruction √(2/π)<1. -/
theorem main : Real.sqrt (2/Real.pi) < 1 := by
  sorry

end OMA.S_mo_141191