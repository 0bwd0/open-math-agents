import Mathlib

/-!
Title: Does Alexandrov space satisfy a reverse doubling condition?
Source: https://mathoverflow.net/questions/227767

The closed unit interval, with its intrinsic Euclidean metric and one-dimensional
Hausdorff (length) measure, is a non-degenerate one-dimensional Alexandrov space
of curvature at least zero.  For this model the length of a metric ball is the
following elementary formula.  The assertion below records that the proposed
uniform reverse-doubling constant does not exist, already in this Alexandrov
space.
-/
namespace OMA.S_mo_227767

def ballVol (x r : ℝ) : ℝ :=
  max 0 (min 1 (x + r) - max 0 (x - r))

theorem main :
    ¬ ∃ C : ℝ, 1 < C ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r → r < (1 / 2 : ℝ) →
        C * ballVol x r ≤ ballVol x (2 * r) := by
  sorry

end OMA.S_mo_227767
