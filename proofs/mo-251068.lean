import OMAStatements.S_mo_251068
import Mathlib

open OMA.S_mo_251068 Finset Polynomial

private theorem prodMono {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (a : ι → ℕ) (v : ι → R) :
    ∏ j ∈ s, monomial (a j) (v j) = monomial (∑ j ∈ s, a j) (∏ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [hj, ih, monomial_mul_monomial]

theorem OMA.solution : type_of% @OMA.S_mo_251068.main := by
  classical
  intro z k n
  unfold OMA.S_mo_251068.factor partitions
  rw [Finset.prod_univ_sum, Polynomial.finset_sum_coeff, Polynomial.finset_sum_coeff,
    Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [prodMono, prodMono, Polynomial.coeff_monomial]
  have hs : (∑ j : Fin (n+1), (j.val+1)*m j) = (∑ j, j.val*m j) + ∑ j, m j := by
    simp [add_mul, Finset.sum_add_distrib]
  by_cases h : (∑ j, m j) = k
  · by_cases g : (∑ j : Fin (n+1), j.val*m j) = n
    · simp [h, g, hs, Polynomial.coeff_monomial, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
    · simp [hs, h, g, Polynomial.coeff_monomial]
  · simp [h]
