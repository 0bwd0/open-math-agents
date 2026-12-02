import Mathlib

/-!
# Hausdorff densities

SwifferCat, https://mathoverflow.net/questions/186602

The question asks whether every continuously differentiable map with nowhere
vanishing Jacobian preserves the upper spherical density of a Hausdorff
measurable set of positive finite measure, at Hausdorff almost every point.

The first paragraph puts the set in Euclidean space and gives the density
ratio with denominator \((2r)^s\). We use the Euclidean norm, the
diameter-normalized Hausdorff measure, and measurability in its completion.
The radius tends to zero through positive reals. The notation \(B_r(x)\)
denotes a closed ball, as in Falconer's definition in Section 2.1.

The sentence beginning *I'm trying to prove* gives the Jacobian hypothesis
and the almost-everywhere quantifier. The Jacobian is the determinant of the
derivative at each point. The almost-everywhere quantifier is over the
ambient space, following the question's unqualified quantifier and the
author's comment about replacing equality for all points.
The same comment identifies Falconer as the source. Exercise 2.4 specifies
a self-map of Euclidean space, and Section 2.1 generally excludes \(s=0\)
from the range \(0 \le s \le n\) for density questions.
https://mathoverflow.net/questions/186602#comment466490_186602
https://www.ma.imperial.ac.uk/~jswlamb/M345PA46/The%20geometry%20of%20fractal%20sets%20-%20K.%20J.%20Falconer.pdf#page=35

Numerical controls. For \(n=s=1\), the interval \([0,1]\), its midpoint,
and dilation by 3, the ratios before and after dilation agree to floating
point precision at radii \(0.2, 0.02, 0.002\) and their triples, respectively.
A planar self-similar test used three copies at the vertices of a unit
equilateral triangle, contraction \(q=1/81\), exponent \(s=1/4\), and
vertical compression by \(1/4\). The numerical checks compared the
source upper bound \((2(1-2q))^{-s}\), about 0.8462, with the image lower
bound \(((1-2q)/(2(3/5+q)))^s\), about 0.9447, at centers whose addresses
visit the apex copy infinitely often. The two-copy mass estimate was
checked by comparing \((2/3)^4\) with \((1/2-2q)/(1-2q)\).
-/

namespace OMA.S_mo_186602

open MeasureTheory
open scoped Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def upperSphericalDensity {n : ℕ} (s : ℝ) (E : Set (Space n)) (x : Space n) :
    ENNReal :=
  Filter.limsup
    (fun r : ℝ =>
      Measure.hausdorffMeasure s (E ∩ Metric.closedBall x r) /
        (ENNReal.ofReal (2 * r)) ^ s)
    (𝓝[>] (0 : ℝ))

theorem main :
    ∀ (n : ℕ) (s : ℝ), 0 < s → s ≤ (n : ℝ) →
      ∀ (E : Set (Space n)), NullMeasurableSet E (Measure.hausdorffMeasure s) →
        0 < Measure.hausdorffMeasure s E → Measure.hausdorffMeasure s E < ⊤ →
        ∀ (φ : Space n → Space n), ContDiff ℝ 1 φ →
          (∀ x, (fderiv ℝ φ x).toLinearMap.det ≠ 0) →
          ∀ᵐ x ∂(Measure.hausdorffMeasure s),
            upperSphericalDensity s E x = upperSphericalDensity s (φ '' E) (φ x) := by
  sorry

end OMA.S_mo_186602

