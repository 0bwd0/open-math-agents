import Mathlib

namespace OMA.S_mo_131165

/-- In dimension one with ν₁=0, coincident shifts at 1 and ν₂=ν₃=3/4
    produce the non-absolutely-integrable kernel |q−1|^(−3/2). This verifies
    one singular sign choice; it does not assert that an opposite-sign
    integral converges or formalize a Fourier-convolution formula.
    Source: https://mathoverflow.net/questions/131165
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ¬ MeasureTheory.Integrable (fun q : ℝ => (|q - 1| ^ (3 / 4 : ℝ) * |q - 1| ^ (3 / 4 : ℝ))⁻¹) := by
  sorry

end OMA.S_mo_131165