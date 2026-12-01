import Mathlib

/-! # An alternative representation of the principal symbol of the Laplace operator
https://mathoverflow.net/questions/330412

Counterexample in the global Cartesian chart of Euclidean three-space. A first-order
operator on vector fields has matrix coefficients `a k` of the partial derivatives
and a zeroth-order coefficient `b`; only the former enter its symbol.
-/
namespace OMA.S_mo_330412
open scoped ContDiff
abbrev I := Fin 3
abbrev E := I → ℝ
abbrev Mat := Matrix I I ℝ
noncomputable def dir (X : E → E) (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x (X x)
noncomputable def partialOp (i : I) : (E → ℝ) → E → ℝ := dir (fun _ => Pi.single i 1)
noncomputable def lap (f : E → ℝ) (x : E) := ∑ i, partialOp i (partialOp i f) x
structure Operator where
  a : I → E → Mat
  b : E → Mat
  smoothA : ∀ k i j, ContDiff ℝ ∞ (fun x => a k x i j)
  smoothB : ∀ i j, ContDiff ℝ ∞ (fun x => b x i j)
noncomputable def Operator.act (D : Operator) (U : E → E) (x : E) : E :=
  (D.b x).mulVec (U x) + ∑ k, (D.a k x).mulVec (fun j => partialOp k (fun y => U y j) x)
noncomputable def Operator.symb (D : Operator) (x ξ : E) : Mat := ∑ k, ξ k • D.a k x
noncomputable def quad (ξ : E) : ℝ := ∑ k, (ξ k)^2

theorem main : (∃ X : I → E → E, (∀ i, ContDiff ℝ ∞ (X i)) ∧
    ∀ f : E → ℝ, ContDiff ℝ ∞ f → ∀ x, lap f x = ∑ i, dir (X i) (dir (X i) f) x) ∧
    (¬ ∃ D : Operator, ∀ x ξ, (D.symb x ξ).det ^ 2 = (quad ξ)^3) ∧
    (∃ D : Operator, ∀ x ξ, ((D.symb x ξ) * (D.symb x ξ).transpose).trace = 3 * quad ξ) := by sorry
end OMA.S_mo_330412
