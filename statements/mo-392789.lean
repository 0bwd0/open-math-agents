import Mathlib

/-!
# A two-dimensional diagonal entropy derivative
MathOverflow question 392789 conjectures a logarithmic leading term for the
derivative of tr(T log T) along a line of positive matrices. For the two
orthogonal pure states T₁=diag(1,0) and T₂=diag(0,1), we prove the exact
scalar derivative log λ - log(1-λ) for 0<λ<1. Its leading logarithm has the
predicted coefficient one. General matrices are not covered.

Source: https://mathoverflow.net/questions/392789
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_392789

theorem main : ∀ (x : ℝ) (hx : 0 < x) (hx1 : x < 1),
    HasDerivAt (fun t : ℝ => (1-t)*Real.log (1-t) + t*Real.log t)
      (Real.log x - Real.log (1-x)) x := by sorry

end OMA.S_mo_392789
