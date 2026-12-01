import OMAStatements.S_mo_304189
import Mathlib

open Polynomial OMA.S_mo_304189

private theorem linear_mem {k : Type*} [Field k] (S : Subalgebra k k[X]) {p : k[X]}
    (hp : p ∈ S) (h : p.natDegree = 1) : X ∈ S := by
  obtain ⟨a, ha, b, rfl⟩ := natDegree_eq_one.mp h
  have hc (c : k) : C c ∈ S := S.algebraMap_mem c
  have hx := S.mul_mem (hc a⁻¹) (S.sub_mem hp (hc b))
  simpa [← mul_assoc, ← C_mul, ha] using hx

private theorem getX {k : Type*} [Field k] (S : Subalgebra k k[X]) (n : ℕ) :
    ∀ p q : k[X], p ∈ S → q ∈ S → passes n p q → X ∈ S := by
  have red {a b : k[X]} (ha : a ∈ S) (hb : b ∈ S) : reduce a b ∈ S :=
    S.sub_mem ha (S.mul_mem (S.algebraMap_mem _) (S.pow_mem hb _))
  induction n with
  | zero =>
    intro p q hp hq h
    rcases h with h|h
    · exact linear_mem S hp h
    · exact linear_mem S hq h
  | succ n ih =>
    intro p q hp hq h
    rcases h with h|h|⟨_, _, _, h⟩|⟨_, _, _, h⟩
    · exact linear_mem S hp h
    · exact linear_mem S hq h
    · exact ih _ _ (red hp hq) hq h
    · exact ih _ _ hp (red hq hp) h

theorem OMA.solution : type_of% @OMA.S_mo_304189.main := by
  intro k _ _ f g _ _ _ h
  let S := Algebra.adjoin k ({f,g} : Set k[X])
  have hx : X ∈ S := getX S _ f g (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp)) h
  apply top_unique
  intro p ht
  clear ht
  change p ∈ S
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact S.add_mem hp hq
  | monomial n a => rw [← C_mul_X_pow_eq_monomial]; exact S.mul_mem (S.algebraMap_mem _) (S.pow_mem hx _)
