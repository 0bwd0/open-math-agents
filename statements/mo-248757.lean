import Mathlib
/-! # Volume difference in random approximation of polytope
https://mathoverflow.net/questions/248757 -/
namespace OMA.S_mo_248757
open MeasureTheory Set
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
noncomputable def loss {d m n : ℕ} (v : Fin m → E d) (x : Fin n → Fin m) : ℝ :=
  let K := convexHull ℝ (range v)
  volume.real (K \ convexHull ℝ (range (v ∘ x))) / volume.real K
/-- The iid expectation of the relative missing volume is bounded by the sum of the vertex omission probabilities. -/
theorem main : ∀ (d m n : ℕ), 0 < d → 0 < m → 0 < n → ∀ (v : Fin m → E d),
  Function.Injective v → (convexHull ℝ (range v)).extremePoints ℝ = range v →
  0 < volume.real (convexHull ℝ (range v)) → ∀ (f : Fin m → ℝ),
  (∀ j, 0 < f j) → (∑ j, f j) = 1 →
  (∑ x : Fin n → Fin m, (∏ i, f (x i)) * loss v x) ≤ ∑ j, (1 - f j)^n := by sorry
end OMA.S_mo_248757
