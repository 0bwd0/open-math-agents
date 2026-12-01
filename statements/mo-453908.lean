import Mathlib

/-!
# Finite differences of a reciprocal rising factorial

The question states a general finite-difference identity used in its Mellin
transform calculation. This checks the cases n = 2, k = 1 and k = 2,
for complex arguments away from the poles.

Source: https://mathoverflow.net/questions/453908
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_453908

theorem main : ∀ s : ℂ, s ≠ 0 → s+1 ≠ 0 → s+2 ≠ 0 → s+3 ≠ 0 → s+4 ≠ 0 →
    (1/(s*(s+1)*(s+2)) - 1/((s+1)*(s+2)*(s+3)) =
      3/(s*(s+1)*(s+2)*(s+3))) ∧
    (1/(s*(s+1)*(s+2)) - 2/((s+1)*(s+2)*(s+3)) +
      1/((s+2)*(s+3)*(s+4)) = 12/(s*(s+1)*(s+2)*(s+3)*(s+4))) := by sorry

end OMA.S_mo_453908