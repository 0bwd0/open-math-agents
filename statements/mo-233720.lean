import Mathlib

/-!
The orthogonality calculation underlying the lemma in the question holds in
any real inner product space. The increase in norm is strict exactly when
the added orthogonal vector is nonzero; if it vanishes, equality holds.

Source: https://mathoverflow.net/questions/233720
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

open scoped InnerProductSpace

namespace OMA.S_mo_233720

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E), ⟪x, y⟫_ℝ = 0 →
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧ (‖x‖ < ‖x + y‖ ↔ y ≠ 0) := by sorry

end OMA.S_mo_233720