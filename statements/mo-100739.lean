import Mathlib
/-! # Smoothness of the convolution of a singular measure with itself
https://mathoverflow.net/questions/100739

Counterexample up to the boundary: the compact strictly convex graph y = x⁴,
parametrized by its horizontal coordinate. Arclength is speed times dt.
-/
namespace OMA.S_mo_100739
open MeasureTheory Set
abbrev Plane := ℝ × ℝ
def curve (t : ℝ) : Plane := (t, t^4)
noncomputable def arc : Measure Plane := Measure.map curve ((volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun t => ENNReal.ofReal (Real.sqrt (1 + (4*t^3)^2))))
def sums : Set Plane := (fun p : ℝ × ℝ × ℝ => curve p.1 + curve p.2.1 + curve p.2.2) '' (Icc (-1) 1 ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1))
theorem main : ¬ ∃ f : Plane → ℝ, ContinuousOn f sums ∧ (arc.conv arc).conv arc = (volume.restrict sums).withDensity (fun x => ENNReal.ofReal (f x)) := by sorry
end OMA.S_mo_100739
