import Mathlib

/-! # Variational inequality on Manifold
https://mathoverflow.net/questions/172547

Necessary instance of the proposed inequality: the flat circle of circumference
one, with conjugate exponents 2 and 2. In the arc-length coordinate with the two
endpoints identified, an H¹ function has an absolutely continuous representative.
We use its value at the seam and its L² derivative as coordinates; periodicity
is exactly the zero-integral condition on the derivative.
-/
namespace OMA.S_mo_172547
open MeasureTheory Set

noncomputable def arc : Measure ℝ := volume.restrict (Ioc 0 1)

structure CircleH1 where
  base : ℝ
  slope : Lp ℝ 2 arc
  periodic : ∫ x, slope x ∂arc = 0

noncomputable def value (u : CircleH1) (x : ℝ) : ℝ :=
  u.base + ∫ t in (0 : ℝ)..x, u.slope t

noncomputable def hNorm (u : CircleH1) : ℝ :=
  Real.sqrt (∫ x, (value u x ^ 2 + u.slope x ^ 2) ∂arc)

noncomputable def weakA (u v : CircleH1) : ℝ := ∫ x, u.slope x * v.slope x ∂arc

noncomputable def dualNormA (u : CircleH1) : ℝ :=
  sSup {z : ℝ | ∃ v : CircleH1, hNorm v ≤ 1 ∧ z = |weakA u v|}

theorem main : ∃ C : ℝ, 0 < C ∧ ∀ u : CircleH1, C * hNorm u ≤ dualNormA u := by sorry

end OMA.S_mo_172547
