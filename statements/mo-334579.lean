import Mathlib

/-! # Intersection of sphere with triangle containing moving vertices
https://mathoverflow.net/questions/334579

A root-free grid test for collision by any deadline. The two spatial parameters
sweep the segment from vertex A to a point of edge BC, hence the whole face.
-/
namespace OMA.S_mo_334579
abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Cube := ℝ × ℝ × ℝ
noncomputable def mix (x y : V) (s : ℝ) := (1-s) • x + s • y
noncomputable def point (a b : Fin 3 → V) (p : Cube) :=
  mix (mix (a 0) (b 0) p.1)
    (mix (mix (a 1) (b 1) p.1) (mix (a 2) (b 2) p.1) p.2.2) p.2.1
noncomputable def bound (a b : Fin 3 → V) : ℝ := 1 + ∑ i, (‖a i‖ + ‖b i‖)
def box (T : ℝ) : Set Cube := Set.Icc 0 T ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
noncomputable def detected (a b : Fin 3 → V) (T : ℝ) (n : ℕ) : Prop :=
  ∃ i j k : Fin (n+1), let p : Cube := ((i.val:ℝ)/n, (j.val:ℝ)/n, (k.val:ℝ)/n);
    p.1 ≤ T ∧ |‖point a b p‖ - 1| ≤ 6 * bound a b / n

theorem main : ∀ (a b : Fin 3 → V) (T : ℝ), T ∈ Set.Icc 0 1 →
  ((∃ p ∈ box T, ‖point a b p‖ = 1) ↔ ∀ n : ℕ, 0 < n → detected a b T n) ∧
  ((¬ ∃ p ∈ box T, ‖point a b p‖ = 1) → ∃ N : ℕ, ∀ n ≥ N, ¬ detected a b T n) := by sorry
end OMA.S_mo_334579
