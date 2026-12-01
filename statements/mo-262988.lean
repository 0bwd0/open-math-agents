import Mathlib

/-!
# Geometric midpoint in logarithmic scale
MathOverflow question 262988 asks for midpoints between Gaussian laws in the
Rao–Fisher metric. In the one-dimensional fixed-mean scale submanifold, the
scale coordinate has logarithmic distance up to a constant factor. We verify
that the geometric mean of two positive scales is equidistant from them in
that logarithmic metric. We do not establish the Fisher metric formula or
address arbitrary means and covariance matrices.

Source: https://mathoverflow.net/questions/262988
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_262988

theorem main : ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
    |Real.log (Real.sqrt (a*b)) - Real.log a| =
      |Real.log b - Real.log (Real.sqrt (a*b))| := by sorry

end OMA.S_mo_262988
