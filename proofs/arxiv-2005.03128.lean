import OMAStatements.S_arxiv_2005_03128
import Mathlib

namespace OMA.S_arxiv_2005_03128
open Polynomial

private lemma dM_monomial (a c : ℤ) (m : ℕ) :
    dM a (C c * X ^ m) = C (c * ((m : ℤ) + a)) * X ^ (m + 1) := by
  simp only [dM, d, derivative_C_mul_X_pow]
  cases m with
  | zero =>
    simp [mul_assoc, mul_comm, mul_left_comm]
  | succ n =>
    simp only [Nat.cast_succ, Nat.add_sub_cancel]
    have h1 : X ^ 2 * (C (c * ((n : ℤ) + 1)) * X ^ n) =
        C (c * ((n : ℤ) + 1)) * X ^ (n + 2) := by
      ring
    have h2 : C c * X ^ (n + 1) * (C a * X) = C (c * a) * X ^ (n + 2) := by
      rw [map_mul]; ring
    rw [h1, h2, ← add_mul, ← map_add]
    congr 2
    ring

private lemma descPoch_eval_succ (r : ℤ) (k : ℕ) :
    (descPochhammer ℤ (k + 1)).eval (r + 1) = (r + 1) * (descPochhammer ℤ k).eval r := by
  induction k with
  | zero =>
    simp [descPochhammer_one]
  | succ k ih =>
    conv_lhs => rw [descPochhammer_succ_right ℤ (k + 1)]
    rw [eval_mul, ih, descPochhammer_succ_right ℤ k, eval_mul]
    simp only [eval_sub, eval_X, eval_natCast]
    push_cast
    ring

private lemma fact_mul_choose_succ (r : ℤ) (k : ℕ) :
    ((k + 1).factorial : ℤ) * Ring.choose (r + 1) (k + 1) =
      (r + 1) * (k.factorial : ℤ) * Ring.choose r k := by
  have h1 : (k.factorial : ℤ) * Ring.choose r k = (descPochhammer ℤ k).eval r := by
    have := Ring.descPochhammer_eq_factorial_smul_choose r k
    rw [← Polynomial.eval_eq_smeval] at this
    simpa [nsmul_eq_mul] using this.symm
  have h2 : ((k + 1).factorial : ℤ) * Ring.choose (r + 1) (k + 1) =
      (descPochhammer ℤ (k + 1)).eval (r + 1) := by
    have := Ring.descPochhammer_eq_factorial_smul_choose (r + 1) (k + 1)
    rw [← Polynomial.eval_eq_smeval] at this
    simpa [nsmul_eq_mul] using this.symm
  rw [h2, mul_assoc, h1, descPoch_eval_succ]

private lemma main_proof : ∀ (a : ℤ) (ℓ k : ℕ),
    (dM a)^[k] (X ^ ℓ) =
      C ((k.factorial : ℤ) * Ring.choose ((ℓ : ℤ) + k + a - 1) k) * X ^ (ℓ + k) := by
  intro a ℓ k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, dM_monomial]
    have hr : ((ℓ : ℤ) + (k + 1 : ℕ) + a - 1) = ((ℓ : ℤ) + k + a - 1) + 1 := by
      push_cast; ring
    rw [hr, fact_mul_choose_succ]
    have hcoeff : ((k.factorial : ℤ) * Ring.choose ((ℓ : ℤ) + k + a - 1) k) * (((ℓ + k : ℕ) : ℤ) + a) =
        ((ℓ : ℤ) + k + a - 1 + 1) * (k.factorial : ℤ) * Ring.choose ((ℓ : ℤ) + k + a - 1) k := by
      push_cast; ring
    rw [hcoeff, Nat.add_assoc]

end OMA.S_arxiv_2005_03128

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_03128.main := OMA.S_arxiv_2005_03128.main_proof
