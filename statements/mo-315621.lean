import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card

/-!
# A subpolynomial bound for integral points on Mordell curves

Source: https://mathoverflow.net/questions/315621/uniform-boundedness-of-integral-points-for-mordells-equation

We state the author's explicitly conjectured O_ε(|d|^ε) bound, not the
stronger absolute uniform bound that the post asks about separately.
-/

namespace OMA.S_mo_315621

/-- Integer affine points on the curve y² = x³ − d. -/
def IsMordellPoint (d : ℤ) (P : ℤ × ℤ) : Prop :=
  P.2 ^ 2 = P.1 ^ 3 - d

/-- The bounding constant may depend on ε but not on d. -/
theorem main :
∀ (ε : ℝ) (_hε : 0 < ε),
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℤ, d ≠ 0 →
      ∃ points : Finset (ℤ × ℤ), (∀ P, P ∈ points ↔ IsMordellPoint d P) ∧
        (points.card : ℝ) ≤ C * Real.rpow (d.natAbs : ℝ) ε := by
  sorry

end OMA.S_mo_315621
