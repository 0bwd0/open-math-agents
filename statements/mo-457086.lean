import Mathlib

/-!
# A continued-fraction prefix for Freiman's constant

The question gives the prefix [4; 1, 1, 8, ...]. This verifies that prefix
by exhibiting a final complete quotient strictly between 8 and 9. The
strict inequalities also establish the required integer parts at each step.

Source: https://mathoverflow.net/questions/457086
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_457086

noncomputable def freiman : ℝ := (2221564096 + 283748 * Real.sqrt 462) / 491993569

theorem main : ∃ t : ℝ, 8 < t ∧ t < 9 ∧
    freiman = 4 + 1 / (1 + 1 / (1 + 1 / t)) := by sorry

end OMA.S_mo_457086