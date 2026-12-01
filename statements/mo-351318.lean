import Mathlib
/-! # Can this quadratic program be solved analyticaly?
https://mathoverflow.net/questions/351318
-/
namespace OMA.S_mo_351318
open Finset
noncomputable def cost {n : ℕ} (a b x : Fin n → ℝ) := ∑ i, (a i * x i ^ 2 - 2 * b i * x i)
def feasible {n m : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ) (x : Fin n → ℝ) := E.mulVec x = f ∧ ∀ i, 0 ≤ x i
/-- Linear equations for the equality-constrained stationary point on a coordinate face. -/
def faceSystem {n m : ℕ} (a b : Fin n → ℝ) (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ) (Z : Finset (Fin n)) (x : Fin n → ℝ) := E.mulVec x = f ∧ (∀ i ∈ Z, x i = 0) ∧ ∀ d : Fin n → ℝ, E.mulVec d = 0 → (∀ i ∈ Z, d i = 0) → ∑ i, (a i * x i - b i) * d i = 0
/-- Enumerate the coordinate faces, solve one linear system per face, discard
infeasible solutions and take the candidate of lowest objective value. -/
theorem main : ∀ (n m : ℕ) (_ : 0 < m) (_ : m < n) (a b : Fin n → ℝ) (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ) (pEq : Fin n → ℝ), (∀ i, 0 < a i) → ∑ i, a i = 1 → (∀ i, 0 ≤ b i) → (∀ j i, E j i ∈ Set.Icc 0 1) → Function.Surjective E.mulVec → (∀ i, 0 < b i / a i) → E.mulVec (fun i => b i / a i) ≠ f → feasible E f pEq → (∀ i, pEq i = (a i)⁻¹) →
 (∀ Z x y, faceSystem a b E f Z x → faceSystem a b E f Z y → x = y) ∧
 (let C := fun x => feasible E f x ∧ ∃ Z, faceSystem a b E f Z x;
 ∃ x, C x ∧ (∀ y, feasible E f y → y ≠ x → cost a b x < cost a b y) ∧
 ∀ y, (C y ∧ ∀ z, C z → cost a b y ≤ cost a b z) ↔ y = x) := by sorry
end OMA.S_mo_351318
