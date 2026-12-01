import Mathlib

/-! # Is the drift Laplace equation Euler–Lagrange exactly for exact drift?
https://mathoverflow.net/questions/491243

Test the proposed equivalence on the standard flat circle ℝ/ℤ, writing smooth fields in their periodic coordinate on its universal cover. A smooth first-order density L(x,y,v) defines the action by integration over one period. Its Euler expression below is the total x-derivative of L_v minus L_y, on a second jet (y,v,a). Equality of equations permits a smooth strictly positive multiplier, as in the weighted energy argument. -/
namespace OMA.S_mo_491243
open scoped ContDiff

abbrev Density := ℝ → ℝ → ℝ → ℝ

noncomputable def EL (L : Density) (x y v a : ℝ) : ℝ :=
  deriv (fun t => deriv (L t y) v) x + deriv (fun z => deriv (L x z) v) y * v +
  deriv (fun w => deriv (L x y) w) v * a - deriv (fun z => L x z v) y

def CircleField (h : ℝ → ℝ) : Prop := Function.Periodic h 1 ∧ ContDiff ℝ ∞ h

def CircleDensity (L : Density) : Prop :=
  (∀ y v, Function.Periodic (fun x => L x y v) 1) ∧
  ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => L p.1 p.2.1 p.2.2)

theorem main : ∀ θ f : ℝ → ℝ, CircleField θ → CircleField f →
    ((∃ L m : Density, CircleDensity L ∧ CircleDensity m ∧
      (∀ x y v, 0 < m x y v) ∧ ∀ x y v a, EL L x y v a = m x y v * (a + θ x * v - f x)) ↔
    ∃ φ : ℝ → ℝ, CircleField φ ∧ ∀ x, deriv φ x = θ x) := by sorry

end OMA.S_mo_491243
