import Mathlib
/-! # A tensor equation related to an invariant of a diffeomorphism
https://mathoverflow.net/questions/204080

Negative answer, by existence of a global plane counterexample of type p=1,q=0.
All tensor fields are given by their coefficients in Cartesian coordinates.
-/
namespace OMA.S_mo_204080
open scoped ContDiff
abbrev I := Fin 2
abbrev E := I → ℝ
abbrev Vec := E → E
abbrev EndF := E → I → I → ℝ
abbrev Bil := E → I → I → I → ℝ
noncomputable def jac (f : E → E) (x : E) (a i : I) : ℝ := fderiv ℝ f x (Pi.single i 1) a
-- First index is the output; the contraction inserts S in T's first input.
theorem main : ∃ (f g : E → E) (S : Vec) (R : EndF) (T : Bil),
  ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f ∧ f 0 = 0 ∧
  ContDiff ℝ ∞ S ∧ ContDiff ℝ ∞ R ∧ ContDiff ℝ ∞ T ∧
  (∀ x a, S (f x) a = ∑ b, jac f x a b * S x b) ∧
  (∀ x a j, (∑ k, R (f x) a k * jac f x k j) - (∑ b, jac f x a b * R x b j) =
    ∑ b, jac f x a b * ∑ i, S x i * T x b i j) ∧
  (∀ x, ∃ b j, (∑ i, S x i * T x b i j) ≠ 0) ∧
  ¬ ∃ Q : Bil, ContDiff ℝ ∞ Q ∧ ∀ x a i j,
    (∑ k, ∑ l, Q (f x) a k l * jac f x k i * jac f x l j) - (∑ b, jac f x a b * Q x b i j) = ∑ b, jac f x a b * T x b i j := by sorry
end OMA.S_mo_204080
