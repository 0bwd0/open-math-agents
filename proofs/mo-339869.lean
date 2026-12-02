import OMAStatements.S_mo_339869
import Mathlib


open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_339869.main := by
  intro k _ p hp _ F
  have hp2 : 2 ≤ p := hp.out.two_le
  have : CharP (MvPolynomial (Fin 3) (DualNumber k)) p := by
    exact charP_of_injective_algebraMap (R := k) (algebraMap k _).injective p
  have heps : (C DualNumber.eps : MvPolynomial (Fin 3) (DualNumber k)) ^ p = 0 := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    rw [← map_pow, pow_add, DualNumber.eps_pow_two, mul_zero, map_zero]
  have heps2 : (C DualNumber.eps : MvPolynomial (Fin 3) (DualNumber k)) * C DualNumber.eps = 0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [F]
    rw [add_pow_char, add_pow_char, mul_pow, mul_pow, heps]
    linear_combination (X 0 * X 1 ^ p * X 2 ^ p) * heps2
  · simp only [F]; rw [zero_pow hp.out.ne_zero]; ring
  · simp only [F]; ring
  · simp only [F]
    intro h
    have := congrArg (coeff (Finsupp.single 0 1 + Finsupp.single 1 p)) h
    rw [mul_assoc, mul_assoc, X_pow_eq_monomial, X_pow_eq_monomial, X, X, monomial_mul, monomial_mul] at this
    simp only [coeff_add, coeff_C_mul, coeff_monomial] at this
    have h1 : ¬ (Finsupp.single (1 : Fin 3) 1 + Finsupp.single 0 p = Finsupp.single 0 1 + Finsupp.single 1 p) := by
      intro e
      have := congrArg (fun f => f 1) e
      simp at this
      omega
    rw [if_neg h1, if_pos trivial, mul_zero, add_zero, mul_one, mul_one,
      add_comm (ite _ _ _) (ite (Finsupp.single (0 : Fin 3) 1 = _) _ _), add_eq_left] at this
    have := congrArg TrivSqZeroExt.snd this
    simp at this
