import Mathlib
/-! # When does h-vector symmetry imply Gorenstein?
https://mathoverflow.net/questions/498219

A sufficient condition is that the quotient be Artinian level. In dimension zero the
h-vector is the Hilbert function, and the Gorenstein criterion is socle dimension one.
-/
namespace OMA.S_mo_498219
open MvPolynomial
abbrev P (K : Type*) [Field K] (n : ℕ) := MvPolynomial (Fin n) K
variable {K : Type*} [Field K] {n : ℕ}
noncomputable def piece (I : Ideal (P K n)) (i : ℕ) : Submodule K (P K n ⧸ I) :=
  (homogeneousSubmodule (Fin n) K i).map (Ideal.Quotient.mkₐ K I).toLinearMap

def socle (I : Ideal (P K n)) : Submodule K (P K n ⧸ I) where
  carrier := {a | ∀ j : Fin n, Ideal.Quotient.mk I (X j) * a = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb j; rw [mul_add, ha j, hb j, add_zero]
  smul_mem' := by intro k a ha j; rw [mul_smul_comm, ha j, smul_zero]

theorem main : ∀ (K : Type*) [Field K] (n : ℕ) (_ : 0 < n) (I : Ideal (P K n)),
    (∀ p ∈ I, ∀ i, homogeneousComponent i p ∈ I) →
    ∀ (s : ℕ), 0 < s → Module.Finite K (P K n ⧸ I) →
    Module.finrank K (piece I 0) = 1 → (∀ i > s, piece I i = ⊥) →
    socle I ≤ piece I s →
    (∀ i ≤ s, Module.finrank K (piece I i) = Module.finrank K (piece I (s-i))) →
    Module.finrank K (socle I) = 1 := by sorry
end OMA.S_mo_498219
