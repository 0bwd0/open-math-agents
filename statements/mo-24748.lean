import Mathlib

/-!
# An immersion of the 3-sphere into R^4 minus a line that lifts the Hopf fibration

Source: https://mathoverflow.net/questions/24748

The question: let Y be R^4 minus a coordinate line, which retracts to R^3 minus a point,
which retracts to S^2. What is an explicit immersion S^3 → Y whose composition with the
above retraction gives the Hopf fibration?

The question asks for a construction, so the precise mathematical claim behind it, and the
one formalized here, is the existence claim: there is an immersion of S^3 into Y whose
composition with the retraction Y → S^2 is the Hopf fibration. A proof has to exhibit the
map, which is what the question asks for.

Conventions and reading choices.
* R^4 is `Fin 4 → ℝ` and R^3 is `Fin 3 → ℝ` (coordinates 0-based). Smoothness and the
  Fréchet derivative do not depend on the choice of norm on a finite-dimensional space, so
  using the product norm of `Fin 4 → ℝ` instead of the Euclidean one changes nothing.
* S^3 is the unit sphere `x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1`.
* The coordinate line removed is the last coordinate axis `{y | y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0}`.
* The retraction Y → S^2 is the one of the question: forget the last coordinate (this is
  the retraction of Y onto R^3 minus the origin), then divide by the Euclidean norm (the
  radial retraction of R^3 minus the origin onto the unit sphere S^2). It is `retr` below;
  outside Y it takes the junk value 0 (division by zero), which is irrelevant because the
  statement requires the map to take its values in Y.
* The Hopf fibration is the standard map S^3 → S^2, written with z = x 0 + i x 1 and
  w = x 2 + i x 3 as (z, w) ↦ (2 Re (z conj w), 2 Im (z conj w), |z|^2 - |w|^2).
  It is `hopf` below.
* An immersion S^3 → R^4 is encoded without manifold machinery as a map `f` that is smooth
  (C^∞) on all of R^4 and whose derivative at every point `x` of S^3 is injective on the
  tangent space of S^3 at `x`, that is on the vectors `w` orthogonal to `x`. The restriction
  of such an `f` to S^3 is a smooth immersion in the sense of differential topology (its
  differential at `x` is the restriction of `fderiv ℝ f x` to the tangent space), and
  conversely every smooth immersion S^3 → R^4 is the restriction of such a globally defined
  smooth map, so the encoding is equivalent to the manifold statement.
-/

namespace OMA.S_mo_24748

/-- The Hopf fibration S^3 → S^2 (as a polynomial map R^4 → R^3): with z = x 0 + i x 1 and
w = x 2 + i x 3 it is (2 Re (z conj w), 2 Im (z conj w), |z|^2 - |w|^2). -/
def hopf (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![2 * (x 0 * x 2 + x 1 * x 3), 2 * (x 1 * x 2 - x 0 * x 3),
    x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2]

/-- The retraction of Y = R^4 minus the last coordinate axis onto S^2: forget the last
coordinate, then normalize. (Junk value 0 on the removed axis.) -/
noncomputable def retr (y : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2),
    y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2),
    y 2 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)]

/-- There is a smooth map `f` defined on R^4 which, on the unit sphere S^3, takes values in
Y (off the last coordinate axis), is an immersion (its derivative is injective on every
tangent space of S^3), and whose composition with the retraction Y → S^2 is the Hopf
fibration. -/
theorem main :
    ∃ f : (Fin 4 → ℝ) → (Fin 4 → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      ∀ x : Fin 4 → ℝ, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 →
        ¬ (f x 0 = 0 ∧ f x 1 = 0 ∧ f x 2 = 0) ∧
        (∀ w : Fin 4 → ℝ, x 0 * w 0 + x 1 * w 1 + x 2 * w 2 + x 3 * w 3 = 0 →
          fderiv ℝ f x w = 0 → w = 0) ∧
        retr (f x) = hopf x := by
  sorry

end OMA.S_mo_24748
