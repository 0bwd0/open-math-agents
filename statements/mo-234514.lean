import Mathlib

/-! # A new theorem in projective geometry
https://mathoverflow.net/questions/234514

Normalized affine barycentric coordinates in the frame of the given triangle.
The conic has equation a YZ + b ZX + c XY = 0.
-/
namespace OMA.S_mo_234514
abbrev Pt := ℝ × ℝ × ℝ
def plane (X : Pt) := X.1 + X.2.1 + X.2.2 = 1
def rot (X : Pt) : Pt := (X.2.1,X.2.2,X.1)
def val (K X : Pt) := K.1*X.2.1*X.2.2 + K.2.1*X.2.2*X.1 + K.2.2*X.1*X.2.1
def lin (L X : Pt) := L.1*X.1 + L.2.1*X.2.1 + L.2.2*X.2.2
def along (X P : Pt) (t : ℝ) : Pt := (X.1+t*(P.1-1),X.2.1+t*P.2.1,X.2.2+t*P.2.2)
def mix (D Q : Pt) (s : ℝ) : Pt := (D.1+s*(Q.1-D.1),D.2.1+s*(Q.2.1-D.2.1),D.2.2+s*(Q.2.2-D.2.2))
/-- One cyclic construction. Q is the second intersection, w and v locate the two side intersections on parallels, and u/v is the positive ray parameter. -/
def side (K P D O E : Pt) : Prop := ∃ t w v u s : ℝ,
  let A : Pt := (1,0,0)
  let Q := along A P t
  t ≠ 0 ∧ val K Q = 0 ∧ Q ≠ D ∧ (along A P w).1 = 0 ∧ (along D P v).1 = 0 ∧
  v ≠ 0 ∧ 0 < u/v ∧ w ≠ t ∧ t ≠ 1 ∧ u*(w-t) = v*(1-t) ∧
  O = mix D Q s ∧ O.1 = 0 ∧ E = along D P u

theorem main : ∀ (K P D A₀ B₀ C₀ E F G : Pt),
  K.1 ≠ 0 → K.2.1 ≠ 0 → K.2.2 ≠ 0 → plane P → plane D → val K D = 0 →
  side K P D A₀ E → side (rot K) (rot P) (rot D) (rot B₀) (rot F) →
  side (rot (rot K)) (rot (rot P)) (rot (rot D)) (rot (rot C₀)) (rot (rot G)) →
  ∃ L : Pt, L ≠ (0,0,0) ∧ lin L P = 0 ∧ lin L A₀ = 0 ∧ lin L B₀ = 0 ∧ lin L C₀ = 0 ∧ lin L E = 0 ∧ lin L F = 0 ∧ lin L G = 0 := by sorry
end OMA.S_mo_234514
