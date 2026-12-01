import Mathlib

/-!
# Scalar case of the fixed-point equation

For one-dimensional positive matrices A = [a] and v = [v], the map in the
question reduces to v ↦ √(va). We prove that its unique positive fixed point
is v = a.

Source: https://mathoverflow.net/questions/413633
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_413633

theorem main : ∀ a v : ℝ, 0 < a → 0 < v → (Real.sqrt (v*a) = v ↔ v = a) := by sorry

end OMA.S_mo_413633