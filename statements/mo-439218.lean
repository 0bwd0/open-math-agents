import Mathlib

/-!
# Fourier expansion of a quadratic applied to a cosine
For the question's special case f(x) = c₀ + c₁x + c₂x², the expansion
has only the constant, first, and second cosine harmonics, as displayed below.

Source: https://mathoverflow.net/questions/439218
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_439218

theorem main : ∀ (c₀ c₁ c₂ a ω t : ℝ),
    c₀ + c₁ * (a * Real.cos (ω * t)) + c₂ * (a * Real.cos (ω * t))^2 =
      (c₀ + c₂ * a^2 / 2) + (c₁ * a) * Real.cos (ω * t) +
        (c₂ * a^2 / 2) * Real.cos (2 * (ω * t)) := by sorry

end OMA.S_mo_439218