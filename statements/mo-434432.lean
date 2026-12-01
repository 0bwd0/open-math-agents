import Mathlib

namespace OMA.S_mo_434432

noncomputable def circle₁ (t : ℝ) : ℝ × ℝ × ℝ := (Real.cos t, Real.sin t, 0)
noncomputable def circle₂ (t : ℝ) : ℝ × ℝ × ℝ := (Real.cos t, 0, Real.sin t)
noncomputable def circle₃ (t : ℝ) : ℝ × ℝ × ℝ := (0, Real.sin t, Real.cos t)
def swap₂₃ (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.2, p.2.1)
def swap₁₃ (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.2.2, p.2.1, p.1)
def distSq (p q : ℝ × ℝ × ℝ) : ℝ :=
  (p.1 - q.1)^2 + (p.2.1 - q.2.1)^2 + (p.2.2 - q.2.2)^2

/-- Source: https://mathoverflow.net/questions/434432
The three coordinate great circles on the unit sphere are congruent under
coordinate permutations. The statement proves the corresponding maps are
involutions preserving squared Euclidean distance, and all three curves lie
on the unit sphere. The general surface question is not addressed. -/
theorem main :
    (∀ t, distSq (circle₁ t) (0, 0, 0) = 1 ∧
      distSq (circle₂ t) (0, 0, 0) = 1 ∧ distSq (circle₃ t) (0, 0, 0) = 1) ∧
    (∀ t, swap₂₃ (circle₁ t) = circle₂ t ∧ swap₁₃ (circle₁ t) = circle₃ t) ∧
    (∀ p, swap₂₃ (swap₂₃ p) = p ∧ swap₁₃ (swap₁₃ p) = p) ∧
    (∀ p q, distSq (swap₂₃ p) (swap₂₃ q) = distSq p q ∧
      distSq (swap₁₃ p) (swap₁₃ q) = distSq p q) := by
  sorry

end OMA.S_mo_434432