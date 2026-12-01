import Mathlib
/-! # Surface fitting with convexity requirement
https://mathoverflow.net/questions/73538

For an implicit polynomial fit at level one, impose semi-infinite linear inequalities
on the coefficients: the polynomial must dominate its tangent plane everywhere.
The constraints are independent of the point cloud used in the least squares objective.
-/
namespace OMA.S_mo_73538
open MvPolynomial
abbrev Point := Fin 3 → ℝ
noncomputable def fit {n : ℕ} (basis : Fin n → MvPolynomial (Fin 3) ℝ) (c : Fin n → ℝ) (x : Point) : ℝ := ∑ j, c j * eval x (basis j)
noncomputable def slope {n : ℕ} (basis : Fin n → MvPolynomial (Fin 3) ℝ) (c : Fin n → ℝ) (x : Point) (i : Fin 3) : ℝ := ∑ j, c j * eval x (pderiv i (basis j))
theorem main : ∀ {n : ℕ} (basis : Fin n → MvPolynomial (Fin 3) ℝ) (c : Fin n → ℝ),
 (∀ x y : Point, fit basis c x + ∑ i, slope basis c x i * (y i - x i) ≤ fit basis c y) →
 ConvexOn ℝ Set.univ (fit basis c) ∧ ∀ level : ℝ, Convex ℝ {x | fit basis c x ≤ level} := by sorry
end OMA.S_mo_73538
