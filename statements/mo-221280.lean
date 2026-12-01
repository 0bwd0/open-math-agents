import Mathlib

namespace OMA.S_mo_221280

/-- The domain x>0 and y>x² is polynomially diffeomorphic to the open
positive quadrant: (x,y)↦(x,y−x²), with inverse (u,v)↦(u,v+u²). This
is an explicit example beyond cones, not a classification of all domains.

Source: https://mathoverflow.net/questions/221280
Formalization: The polynomial maps, inverse equations, smoothness and
membership equivalence are stated explicitly on ℝ². -/
theorem main :
    let h : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2-p.1^2)
    let k : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2+p.1^2)
    ContDiff ℝ ⊤ h ∧ ContDiff ℝ ⊤ k ∧
    (∀ p, k (h p)=p) ∧ (∀ p, h (k p)=p) ∧
    (∀ p, (0<p.1 ∧ p.1^2<p.2) ↔ (0<(h p).1 ∧ 0<(h p).2)) := by
  sorry

end OMA.S_mo_221280