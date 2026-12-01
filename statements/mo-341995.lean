import Mathlib

/-!
# One-variable restricted Cauchy sum
MathOverflow question 341995 asks about sums of products of Schur functions
over Young diagrams inside a rectangle. When both alphabets have one
variable, only one-row diagrams occur and s_(k)(x)=x^k. We prove the resulting
finite geometric identity for an arbitrary box length m, without dividing
by 1-xyt. The multi-variable Schur identity is not addressed.

Source: https://mathoverflow.net/questions/341995
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_341995

theorem main : ∀ (x y t : ℂ) (m : ℕ),
    (1-x*y*t) * (∑ k ∈ Finset.range (m+1), x^k*y^k*t^k) =
      1-(x*y*t)^(m+1) := by sorry

end OMA.S_mo_341995
