import Mathlib

/-! # Semiring axioms which almost implement inverse, searching for domains other than lambda calculus
https://mathoverflow.net/questions/450256

A model in endomorphism semirings of function semimodules: each label acts on its own natural-number coordinate.
-/
namespace OMA.S_mo_450256

abbrev Operators (V M : Type) [AddCommMonoid M] := AddMonoid.End ((V → ℕ) → M)

theorem main : ∀ (V M : Type) [Nonempty V] [AddCommMonoid M] [Nontrivial M],
    (∀ a : M, a + a = a) → ∀ (n : ℕ), 2 ≤ n →
    (∀ A : Operators V M, A + A = A) ∧
    ∃ C D : V → Fin n → Operators V M,
      (∀ v i j, i ≠ j → C v i * D v j = 0) ∧
      (∀ v i, C v i * D v i = 1) ∧
      (∀ v, ∑ i, D v i * C v i = 1) ∧
      (∀ v w, v ≠ w → ∀ i j, C v i * D w j = D w j * C v i) := by sorry

end OMA.S_mo_450256
