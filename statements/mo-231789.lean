import Mathlib
/-! # Lines of a linear subspace are in a variety, the space is in the variety?
https://mathoverflow.net/questions/231789

Use homogeneous coordinates on L itself, restricting the equations of X to L.
D consists of vector representatives of general points; density is expressed by
vanishing of polynomials on the affine cones. A projective line is represented
by the span of p and w (independent since q(p)=0 and q(w)≠0).
-/
namespace OMA.S_mo_231789
open MvPolynomial
theorem main : ∀ {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} (_ : 3 ≤ n)
 (q : MvPolynomial (Fin n) K) (_ : Irreducible q) (_ : q.IsHomogeneous 2)
 (E : Set (MvPolynomial (Fin n) K)) (_ : ∀ f ∈ E, ∃ d, f.IsHomogeneous d)
 (D : Set (Fin n → K)) (_ : ∀ p ∈ D, p ≠ 0 ∧ eval p q = 0)
 (_ : ∀ f : MvPolynomial (Fin n) K, (∀ p ∈ D, ∀ t : K, eval (t • p) f = 0) → ∀ x, eval x q = 0 → eval x f = 0)
 (_ : ∀ p ∈ D, ∃ w, eval w q ≠ 0 ∧ ∀ a b : K, ∀ f ∈ E, eval (a • p + b • w) f = 0),
 ∀ x : Fin n → K, x ≠ 0 → ∀ f ∈ E, eval x f = 0 := by sorry
end OMA.S_mo_231789
