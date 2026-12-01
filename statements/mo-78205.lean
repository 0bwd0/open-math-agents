import Mathlib

/-!
# Is there an ellipsoid with given outer normals?
[Source](https://mathoverflow.net/questions/78205)
-/

namespace OMA.S_mo_78205

/-- An axis-aligned ellipsoid in `ℝ^n`, represented as
`{x | ∑ i, coeff i * (x i - center i) ^ 2 = 1}` with `coeff i > 0`. -/
structure AxisAlignedEllipsoid (n : ℕ) where
  center : Fin n → ℝ
  coeff : Fin n → ℝ
  coeff_pos : ∀ i, 0 < coeff i

/-- A point `p` lies on the axis-aligned ellipsoid `E`. -/
def PassesThrough {n : ℕ} (E : AxisAlignedEllipsoid n) (p : Fin n → ℝ) : Prop :=
  ∑ i : Fin n, E.coeff i * (p i - E.center i) ^ 2 = 1

/-- `u` is the unit outer normal to the axis-aligned ellipsoid `E` at `p`. -/
def IsUnitOuterNormal {n : ℕ} (E : AxisAlignedEllipsoid n) (p u : Fin n → ℝ) : Prop :=
  (∑ i : Fin n, u i ^ 2 = 1) ∧
    ∃ lam : ℝ, 0 < lam ∧ ∀ i : Fin n, E.coeff i * (p i - E.center i) = lam * u i

/-- Standard dot product in `ℝ^n`. -/
noncomputable def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

theorem main :
    ∀ (n : ℕ) (p q u v : Fin n → ℝ),
      (∀ i : Fin n, p i ≠ q i) →
      (∑ i : Fin n, u i ^ 2 = 1) →
      (∑ i : Fin n, v i ^ 2 = 1) →
      ((∃! E : AxisAlignedEllipsoid n,
          PassesThrough E p ∧ PassesThrough E q ∧
          IsUnitOuterNormal E p u ∧ IsUnitOuterNormal E q v) ↔
        (0 < dot (p - q) u ∧
          dot (p - q) v < 0 ∧
          ∀ i : Fin n,
            0 < (p i - q i) * ((-dot (p - q) v) * u i - dot (p - q) u * v i))) := by
  sorry

end OMA.S_mo_78205
