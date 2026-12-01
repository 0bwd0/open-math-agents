import Mathlib
/-! # On n-gons inscribed in convex closed curves
https://mathoverflow.net/questions/387507

We exhibit a strictly convex quadrilateral (positive orientations in cyclic order)
and take n = 3. Its curve consists of the four closed sides.
-/
namespace OMA.S_mo_387507
abbrev Pt := EuclideanSpace ℝ (Fin 2)
def turn (x y z : Pt) : ℝ := (y 0-x 0)*(z 1-x 1)-(y 1-x 1)*(z 0-x 0)
noncomputable def area (x y z : Pt) : ℝ := |turn x y z| / 2
noncomputable def per (x y z : Pt) : ℝ := dist x y + dist y z + dist z x
def curve (v : Fin 4 → Pt) (x : Pt) : Prop := ∃ i : Fin 4, x ∈ segment ℝ (v i) (v (i+1))
def best (v : Fin 4 → Pt) (f : Pt → Pt → Pt → ℝ) (x y z : Pt) : Prop :=
  curve v x ∧ curve v y ∧ curve v z ∧ 0 < area x y z ∧
  ∀ a b c, curve v a → curve v b → curve v c → f a b c ≤ f x y z
theorem main : ∃ v : Fin 4 → Pt,
  (∀ i j k, i < j → j < k → 0 < turn (v i) (v j) (v k)) ∧
  (∃ x y z, best v area x y z) ∧ (∃ x y z, best v per x y z) ∧
  ¬ ∃ x y z, best v area x y z ∧ best v per x y z := by sorry
end OMA.S_mo_387507
