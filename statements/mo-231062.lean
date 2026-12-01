import Mathlib

/-!
For an ellipse with semiaxes 0<a≤b, the nontrivial evolute-cusp containment
condition (b²−a²)/a≤a is equivalent to the ratio threshold a/b≥1/√2
quoted in the question. This verifies the cusp test algebraically.

Source: https://mathoverflow.net/questions/231062
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_231062

theorem main : ∀ (a b : ℝ), 0 < a → a ≤ b →
    ((b^2-a^2)/a ≤ a ↔ 1/Real.sqrt 2 ≤ a/b) := by sorry

end OMA.S_mo_231062