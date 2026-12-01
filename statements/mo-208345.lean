import Mathlib
/-! # Strict entropy growth for independent Bernoulli shifts
For independent iid Bernoulli processes with parameters p and q strictly
between 0 and 1, neither equal to 1/2, the mod-2 convolution is iid
Bernoulli with parameter p(1-q)+(1-p)q. Its binary entropy is strictly
larger than either input entropy. The theorem proves this scalar inequality;
it does not claim the general stationary-process result.
Source: https://mathoverflow.net/questions/208345
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_208345
theorem main : ∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
  p ≠ 1/2 → q ≠ 1/2 →
  Real.binEntropy p < Real.binEntropy (p*(1-q)+(1-p)*q) ∧
  Real.binEntropy q < Real.binEntropy (p*(1-q)+(1-p)*q) := by sorry
end OMA.S_mo_208345