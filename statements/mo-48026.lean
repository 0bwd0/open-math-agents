import Mathlib

/-!
# A two-coin likelihood maximizer

For the question's likelihood with one head and one tail and equal positive
coin parameters t, the maximum over positive s is 1/4. The value s=t/log 2
attains it. The general unequal-parameter likelihood is not addressed.

Source: https://mathoverflow.net/questions/48026
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_48026

theorem main : ∀ t : ℝ, 0 < t →
  (∀ s : ℝ, 0 < s → Real.exp (-t/s) * (1-Real.exp (-t/s)) ≤ 1/4) ∧
  0 < t/Real.log 2 ∧
  Real.exp (-t/(t/Real.log 2)) * (1-Real.exp (-t/(t/Real.log 2))) = 1/4 := by sorry

end OMA.S_mo_48026