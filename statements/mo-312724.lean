import Mathlib

namespace OMA.S_mo_312724

/-- https://mathoverflow.net/questions/312724
Matching the dilation exponents in two dimensions gives exactly
α(β−1)=2/q. This checks the scaling relation for the displayed inequality;
it does not prove the Sobolev inequality or the scaling of its norms.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ α β q : ℝ, 2 < q →
    ((∀ t : ℝ, 0 < t →
      t ^ ((1 - α) * (1 - 2 / q) + α * (β - 2 / q)) = t ^ (1 : ℝ)) ↔
    α * (β - 1) = 2 / q) := by
  sorry

end OMA.S_mo_312724