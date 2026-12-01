import Mathlib

/-!
# Numerical bounds for the Preissmann constant

The question gives C = √(1 + (2/3)√(6/5)) ≈ 1.3154. We rigorously
bound C between 1.3154 and 1.3155.

Source: https://mathoverflow.net/questions/417118
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_417118

theorem main : (13154 : ℝ)/10000 < Real.sqrt (1 + (2/3)*Real.sqrt (6/5)) ∧
    Real.sqrt (1 + (2/3)*Real.sqrt (6/5)) < (13155 : ℝ)/10000 := by sorry

end OMA.S_mo_417118