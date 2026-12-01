import Mathlib

namespace OMA.S_mo_288206

/-- A standard Gaussian and its negative have the same marginal law, but
    the products `Z·Z` and `Z·(-Z)` have different laws. Thus the two
    marginal covariance operators alone do not determine the inner-product
    law when dependence is allowed; these are constant processes on a
    unit-measure parameter space.
    Source: https://mathoverflow.net/questions/288206
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    (ProbabilityTheory.gaussianReal 0 1).map (fun z : ℝ => -z) = ProbabilityTheory.gaussianReal 0 1 ∧
    (ProbabilityTheory.gaussianReal 0 1).map (fun z : ℝ => z*z) ≠
      (ProbabilityTheory.gaussianReal 0 1).map (fun z : ℝ => z*(-z)) := by
  sorry

end OMA.S_mo_288206