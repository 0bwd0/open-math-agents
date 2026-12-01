import Mathlib

/-!
# MathOverflow 383289: random points and hyperplane rejection

Source: https://mathoverflow.net/questions/383289

The question asks for a lower bound on the number of uniform points from the origin-centered
unit ball needed for a uniform offset in `[-1, 1]` to give a first-coordinate hyperplane missing
their convex hull with probability at most `p`. The bound below holds at each positive dimension
and sample size, so it applies along any sequence of dimensions and sample sizes in the question.

* `Space d` has `d + 1` real coordinates; this indexes every positive dimension and gives the
  first coordinate the index `0`. The closed unit ball and the closed interval carry normalized
  restrictions of Lebesgue measure. The endpoints and the sphere have measure zero.
* `Measure.pi` samples the points independently. Its product with the offset measure averages
  the one-draw rejection probability over the sample, as in the question.
* `failure` means the hyperplane at the sampled offset has empty intersection with the convex
  hull of the range of the point sample. The target `p` is arbitrary in `(0, 1)`, so it may
  depend on the sample size.

Already answered on MathOverflow: no.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_383289

open MeasureTheory Set

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

noncomputable def uniformVolume {E : Type} [MeasureSpace E] (s : Set E) : Measure E :=
  (volume s)⁻¹ • volume.restrict s

noncomputable def trial (d n : ℕ) : Measure ((Fin n → Space d) × ℝ) :=
  (Measure.pi fun _ : Fin n => uniformVolume (Metric.closedBall (0 : Space d) 1)).prod
    (uniformVolume (Icc (-1 : ℝ) 1))

def failure (d n : ℕ) : Set ((Fin n → Space d) × ℝ) :=
  {q | ¬ ∃ z ∈ convexHull ℝ (range q.1), z 0 = q.2}

theorem main : ∀ (d n : ℕ), 0 < n → ∀ (p : ℝ), 0 < p → p < 1 →
    (trial d n).real (failure d n) ≤ p →
    (1 - p) / 4 * ((1 + p) / (2 * Real.sqrt p)) ^ (d + 1) ≤ (n : ℝ) := by
  sorry

end OMA.S_mo_383289
