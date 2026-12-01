import Mathlib

/-!
# envelope function for a linear combination of gaussian distributions
[Source](https://mathoverflow.net/questions/134080)
-/

namespace OMA.S_mo_134080

/-- Standard Gaussian probability density function with mean `μ` and standard deviation `σ`. -/
noncomputable def gaussPDF (μ σ x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2))

/-- Equal-weight mixture of two Gaussians with means `μ₁, μ₂` and common standard deviation `σ`. -/
noncomputable def symmMix (μ₁ μ₂ σ x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * gaussPDF μ₁ σ x + (1 / 2 : ℝ) * gaussPDF μ₂ σ x

/-- Optimal envelope scale factor `a` for a Gaussian envelope with standard deviation `c`
covering `symmMix μ₁ μ₂ σ`. -/
noncomputable def optScale (d σ c : ℝ) : ℝ :=
  (c / σ) * Real.exp (-d ^ 2 / (2 * σ ^ 2) - (c ^ 2 - σ ^ 2) / (2 * σ ^ 2)) *
    Real.cosh (d * c / σ ^ 2)

theorem main :
    ∀ (μ₁ μ₂ σ : ℝ), 0 < σ →
      let b₀ : ℝ := (μ₁ + μ₂) / 2
      let d : ℝ := |μ₁ - μ₂| / 2
      (∃! c₀ : ℝ, 0 < c₀ ∧ c₀ / σ - σ / c₀ = (d / σ) * Real.tanh (d * c₀ / σ ^ 2)) ∧
      (∀ c₀ : ℝ, 0 < c₀ → c₀ / σ - σ / c₀ = (d / σ) * Real.tanh (d * c₀ / σ ^ 2) →
        let a₀ : ℝ := optScale d σ c₀
        0 < a₀ ∧
        (∀ x : ℝ, symmMix μ₁ μ₂ σ x ≤ a₀ * gaussPDF b₀ c₀ x) ∧
        (∀ (a b c : ℝ), 0 < a → 0 < c →
          (∀ x : ℝ, symmMix μ₁ μ₂ σ x ≤ a * gaussPDF b c x) →
          a₀ ≤ a ∧ (a = a₀ → b = b₀ ∧ c = c₀))) := by
  sorry

end OMA.S_mo_134080
