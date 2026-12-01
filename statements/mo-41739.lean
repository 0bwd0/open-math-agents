import Mathlib

/-! # Geometric Proof that Fubini-Study Metric is Round
Source: https://mathoverflow.net/questions/41739

We quantify over all unit homogeneous representatives `[a:b]` of CP¹. In centered sphere coordinates, inverse stereographic projection in the chart `a/b` is the Hopf map below (with `[1:0]` the north pole). The modulus of the Hermitian inner product is understood in the Fubini--Study formula. -/
namespace OMA.S_mo_41739
noncomputable section

def spherePt (a b : ℂ) : ℝ × ℝ × ℝ :=
  (2 * (a * starRingEnd ℂ b).re, 2 * (a * starRingEnd ℂ b).im, ‖a‖^2 - ‖b‖^2)

def dot (p q : ℝ × ℝ × ℝ) : ℝ := p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2

theorem main : ∀ a b c d : ℂ, ‖a‖^2 + ‖b‖^2 = 1 → ‖c‖^2 + ‖d‖^2 = 1 →
    dot (spherePt a b) (spherePt a b) = 1 ∧
    Real.arccos (dot (spherePt a b) (spherePt c d)) =
      2 * Real.arccos ‖starRingEnd ℂ a * c + starRingEnd ℂ b * d‖ := by sorry

end
end OMA.S_mo_41739
