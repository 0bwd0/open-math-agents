import Mathlib
/-! # Is a closed basic 2-form on a principal circle bundle the curvature of a connection?
https://mathoverflow.net/questions/251943

Counterexample in periodic coordinates: take the product circle bundle T³ → T²,
all circles written ℝ/ℤ. In the universal-cover coordinates a form on T³ has
period-one coefficients, and the fundamental vertical field is ∂z. The candidate
curvature is the pullback of dx ∧ dy, which is closed (constant coefficients).
-/
namespace OMA.S_mo_251943
open scoped ContDiff
abbrev Coord := ℝ × ℝ × ℝ
def PeriodicCoeff (f : Coord → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ x y z : ℝ,
    f (x+1,y,z) = f (x,y,z) ∧ f (x,y+1,z) = f (x,y,z) ∧ f (x,y,z+1) = f (x,y,z)
def Connection (a b c : Coord → ℝ) : Prop :=
  PeriodicCoeff a ∧ PeriodicCoeff b ∧ PeriodicCoeff c ∧
  ∀ x y z t : ℝ, a (x,y,z+t) = a (x,y,z) ∧ b (x,y,z+t) = b (x,y,z) ∧ c (x,y,z) = 1
theorem main : ∃ a b c : Coord → ℝ, Connection a b c ∧ ∀ x y z : ℝ,
  deriv (fun u => b (u,y,z)) x - deriv (fun v => a (x,v,z)) y = 1 ∧
  deriv (fun u => c (u,y,z)) x - deriv (fun w => a (x,y,w)) z = 0 ∧
  deriv (fun v => c (x,v,z)) y - deriv (fun w => b (x,y,w)) z = 0 := by sorry
end OMA.S_mo_251943
