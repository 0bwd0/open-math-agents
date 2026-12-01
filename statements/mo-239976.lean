import Mathlib

/-!
# An example of rational linear independence

For the question about checking rational linear independence of algebraic
numbers, we verify the concrete pair 1 and √2: a rational linear relation
between them has both coefficients zero.

Source: https://mathoverflow.net/questions/239976
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_239976

theorem main : ∀ a b : ℚ, (a : ℝ) + (b : ℝ)*Real.sqrt 2 = 0 → a = 0 ∧ b = 0 := by sorry

end OMA.S_mo_239976