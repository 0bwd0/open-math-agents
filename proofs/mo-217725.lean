import OMAStatements.S_mo_217725
import Mathlib
open Polynomial OMA.S_mo_217725
private lemma at_one (k : ℕ) : (P k).eval 1 = (k.factorial : ℂ) := by
 induction k with
 | zero => simp [P]
 | succ k ih => simp [P, ih, Nat.factorial_succ, add_comm]
theorem OMA.solution : type_of% @OMA.S_mo_217725.main := by
 intro n x z μ hz hm h
 have he := congrArg (Polynomial.eval (1 : ℂ)) h
 simp only [eval_sub, eval_pow, eval_one, eval_X, sub_self, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, not_false_eq_true, zero_pow, eval_mul, eval_C, mul_one, at_one, zero_sub, eval_prod] at he
 have hf (j : Fin (n+1)) : (1-z j)*(1-(z j)⁻¹) = (-1) * μ j ^ 2 := by
  rw [hm]; field_simp [hz j]; ring
 simp_rw [hf] at he
 rw [Finset.prod_mul_distrib, Finset.prod_pow] at he
 simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ] at he
 apply (eq_div_iff (by exact_mod_cast (Nat.factorial_ne_zero (2*n+1)))).2
 linear_combination -he
