import Mathlib

/-!
# Total variation on a two-point space
MathOverflow question 424553 asks for ε-nets of finite probability
simplices. In the two-point case, distributions (p,1-p) and (q,1-q) have
total variation distance |p-q|. Consequently the uniform distribution is
within distance 1/2 of every distribution. The asymptotic high-dimensional
covering-number question is not addressed.

Source: https://mathoverflow.net/questions/424553
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_424553

theorem main : ∀ p q : ℝ,
    (|p-q| + |(1-p)-(1-q)|)/2 = |p-q| ∧
    (0 ≤ p → p ≤ 1 → |p-1/2| ≤ 1/2) := by sorry

end OMA.S_mo_424553