import Mathlib

/-!
# Pointwise minimum of two two-step walks

For two two-step walks, the minimum of their totals is at least the sum of
the stepwise minima, and the inequality can be strict even when every
increment is positive. This shows why taking the minimum increment at each
step does not in general reproduce the minimum walk in the question. It is
a deterministic observation and does not by itself determine the law of
the random minimum process.

Source: https://mathoverflow.net/questions/432513
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_432513

theorem main : (∀ a b c d : ℝ, min a b + min c d ≤ min (a+c) (b+d)) ∧
    min (2+1 : ℝ) (1+3) > min 2 1 + min 1 3 := by sorry

end OMA.S_mo_432513