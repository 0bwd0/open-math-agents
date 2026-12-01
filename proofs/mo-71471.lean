import OMAStatements.S_mo_71471
import Mathlib
open OMA.S_mo_71471 Finset
private theorem integrateTerms {ι : Type*} (s : Finset ι) (b a : ℝ) (n : ℕ) (c : ι → ℝ) (d : ι → Fin n → ℕ) :
    cube b a n (fun x => ∑ j ∈ s, c j * ∏ i, x i ^ d j i) = ∑ j ∈ s, c j * ∏ i, moment b a (d j i) := by
  induction n generalizing c with
  | zero => simp [cube]
  | succ n ih =>
    rw [cube]
    have H (t : ℝ) : cube b a n (fun x => ∑ j ∈ s, c j * ∏ i, (Fin.cons t x i) ^ d j i) = ∑ j ∈ s, c j * t ^ d j 0 * ∏ i : Fin n, moment b a (d j i.succ) := by
      simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc] using ih (fun j => c j * t ^ d j 0) (fun j i => d j i.succ)
    simp_rw [H]
    rw [intervalIntegral.integral_finsetSum (f := fun j t => c j * t ^ d j 0 * ∏ i : Fin n, moment b a (d j i.succ)) (by intro j hj; apply Continuous.intervalIntegrable; fun_prop)]
    apply sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_pow, Fin.prod_univ_succ]
    simp [moment, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_71471.main := by
  intro n k m b a hn
  classical
  let P := (univ : Finset (Fin n)).piAntidiag k
  let Q := (univ : Finset (Fin n)).piAntidiag m
  let c := fun z : (Fin n → ℕ) × (Fin n → ℕ) => (Nat.multinomial univ z.1 : ℝ) * Nat.multinomial univ z.2
  let d := fun (z : (Fin n → ℕ) × (Fin n → ℕ)) (i : Fin n) => 2*z.1 i + z.2 i
  convert integrateTerms (P ×ˢ Q) b a n c d using 1
  · congr 1
    funext x
    rw [sum_pow_eq_sum_piAntidiag, sum_pow_eq_sum_piAntidiag, sum_product]
    simp only [P, Q, sum_mul, mul_sum, c, d, pow_add, pow_mul, prod_mul_distrib]
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro q hq
    ring
  · rw [sum_product]
