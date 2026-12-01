import Mathlib
/-! # When does sum of algebraically independent polynomial become dependent?
https://mathoverflow.net/questions/468958

Elimination criterion: form the graph ideal in the joint input/output variables.
The sum preserves independence precisely when this ideal eliminates to zero on
output variables (testable with an input-eliminating Gröbner basis).
-/
namespace OMA.S_mo_468958
open MvPolynomial
abbrev I (n : ℕ) := Option (Fin n)
def family {K : Type*} [Field K] {n : ℕ} (f : Fin n → MvPolynomial (I n) K) (t : MvPolynomial (I n) K) : I n → MvPolynomial (I n) K := Option.elim' t f
noncomputable def graph {K : Type*} [Field K] {n : ℕ} (v : I n → MvPolynomial (I n) K) : Ideal (MvPolynomial (I n ⊕ I n) K) := Ideal.span (Set.range (fun j => X (Sum.inr j) - rename Sum.inl (v j)))
theorem main : ∀ (K : Type*) [Field K] (n : ℕ) (f : Fin n → MvPolynomial (I n) K) (g h : MvPolynomial (I n) K), AlgebraicIndependent K (family f g) → AlgebraicIndependent K (family f h) → (AlgebraicIndependent K (family f (g+h)) ↔ Ideal.comap (rename (R := K) (Sum.inr : I n → I n ⊕ I n)).toRingHom (graph (family f (g+h))) = ⊥) := by sorry
end OMA.S_mo_468958
