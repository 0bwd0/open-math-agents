import OMAStatements.S_mo_302535
import Mathlib

open OMA.S_mo_302535 Finset MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_302535.main := by
  intro n
  unfold degree
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 2
  rw [schur, Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum, coeff_sum, count]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hprod : ∏ t, (monomial (weight t) (1:ℕ) : MvPolynomial (Fin 4) ℕ) ^ (k t) = monomial (∑ t, k t • weight t) 1 := by
    simp_rw [monomial_pow, one_pow]
    exact (monomial_sum_one (R := ℕ) _ _).symm
  rw [hprod, ← map_natCast (C : ℕ →+* MvPolynomial (Fin 4) ℕ), C_mul_monomial, monomial_mul,
    coeff_monomial]
  simp
