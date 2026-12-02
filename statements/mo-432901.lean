import Mathlib

/-!
# Bounded solutions of a fourth-order solitary-wave equation

Source: https://mathoverflow.net/questions/432901

The post asks whether bounded solutions of the displayed linearization
about a squared hyperbolic secant profile must vanish at zero along with
their second derivatives. This includes the case where the profile's
derivative spans the entire bounded solution space. The assumptions encode
the stated translation mode and the four distinct real far-field exponents.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_432901

/-- The profile A sech²(Bx). -/
noncomputable def profile (A B : ℝ) (x : ℝ) : ℝ :=
  A / Real.cosh (B * x) ^ 2

/-- The differential expression in the post, multiplied by C₄. -/
noncomputable def linearized (C₂ C₄ α k₁ k₃ : ℝ) (φ v : ℝ → ℝ) (x : ℝ) : ℝ :=
  C₄ * iteratedDeriv 4 v x + (-C₂ - 2 * α * φ x) * iteratedDeriv 2 v x +
    4 * α * deriv φ x * deriv v x +
    (k₁ + 3 * k₃ * φ x ^ 2 - 2 * α * iteratedDeriv 2 φ x) * v x

theorem main : ∀ (A B C₂ C₄ α k₁ k₃ r₁ r₂ : ℝ),
    A ≠ 0 → 0 < B → C₄ ≠ 0 → 0 < r₁ → r₁ < r₂ →
    (∀ r : ℝ, C₄ * r ^ 4 - C₂ * r ^ 2 + k₁ =
      C₄ * (r ^ 2 - r₁ ^ 2) * (r ^ 2 - r₂ ^ 2)) →
    (∀ x, linearized C₂ C₄ α k₁ k₃ (profile A B) (deriv (profile A B)) x = 0) →
    ∀ v : ℝ → ℝ, ContDiff ℝ 4 v →
      (∃ M : ℝ, ∀ x, |v x| ≤ M) →
      (∀ x, linearized C₂ C₄ α k₁ k₃ (profile A B) v x = 0) →
      v 0 = 0 ∧ iteratedDeriv 2 v 0 = 0 := by
  sorry

end OMA.S_mo_432901
