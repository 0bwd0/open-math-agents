import Mathlib
/-! # Torsion of an elliptic curve injects under reduction - question
https://mathoverflow.net/questions/461736 -/
namespace OMA.S_mo_461736

/-- The homogeneous triple represents the indicated point of the Weierstrass cubic. -/
def Represents {F : Type*} [Field F] {W : WeierstrassCurve F}
    (X Y Z : F) : W.toAffine.Point → Prop
  | .zero => X = 0 ∧ Y ≠ 0 ∧ Z = 0
  | .some x y _ => Z ≠ 0 ∧ X = x * Z ∧ Y = y * Z

/-- Coordinate description of reduction: choose integral homogeneous coordinates
nonzero after specialization, then specialize. -/
def Reduces {R K k : Type*} [CommRing R] [Field K] [Field k] [Algebra R K]
    (W : WeierstrassCurve R) (s : R →+* k)
    (P : (W.map (algebraMap R K)).toAffine.Point) (T : (W.map s).toAffine.Point) : Prop :=
  ∃ X Y Z : R, Represents (algebraMap R K X) (algebraMap R K Y) (algebraMap R K Z) P ∧
    Represents (s X) (s Y) (s Z) T

theorem main : ∀ (K R k : Type) [Field K] [DecidableEq K] [NumberField K] [CommRing R] [IsDomain R]
    [Algebra R K] [IsFractionRing R K] [IsIntegralClosure R ℤ K] [Field k] [Finite k]
    (s : R →+* k), Function.Surjective s → ∀ (W : WeierstrassCurve R), s W.Δ ≠ 0 →
    ∀ (m : ℕ), 0 < m → ∀ (P Q : (W.map (algebraMap R K)).toAffine.Point)
    (T : (W.map s).toAffine.Point), m • P = 0 → m • Q = 0 →
    Reduces W s P T → Reduces W s Q T → P = Q := by sorry
end OMA.S_mo_461736
