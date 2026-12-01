import Mathlib

/-! # When is the envelope of a family of circles convex?
https://mathoverflow.net/questions/513505

For the outer envelope (the frontier of the swept disks), convexity means
convexity of the filled region, not of its frontier as a point set. The
radius surplus over each parameter chord must cover the center's deviation
from that chord. -/
namespace OMA.S_mo_513505

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def swept (I : Set ℝ) (C : ℝ → Plane) (r : ℝ → ℝ) : Set Plane :=
  {x | ∃ t ∈ I, x ∈ Metric.closedBall (C t) (r t)}

theorem main : ∀ (l u : ℝ) (C : ℝ → Plane) (r : ℝ → ℝ), l < u →
    ContinuousOn C (Set.Icc l u) → ContinuousOn r (Set.Icc l u) →
    (∀ t ∈ Set.Icc l u, 0 < r t) →
    (∀ s ∈ Set.Icc l u, ∀ t ∈ Set.Icc l u, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ‖a • C s + b • C t - C (a*s+b*t)‖ + (a*r s+b*r t) ≤ r (a*s+b*t)) →
    Convex ℝ (swept (Set.Icc l u) C r) := by sorry

end OMA.S_mo_513505
