import OMAStatements.S_mo_217725
import Mathlib

open Polynomial in
theorem OMA.S_mo_217725.prod_coeff_aux {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Polynomial ℂ)
    (h : ∀ i ∈ s, (f i).coeff 0 = 1) :
    (∏ i ∈ s, f i).coeff 0 = 1 ∧ (∏ i ∈ s, f i).coeff 1 = ∑ i ∈ s, (f i).coeff 1 := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    obtain ⟨ih0, ih1⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have ha0 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    constructor
    · rw [Polynomial.mul_coeff_zero, ih0, ha0, one_mul]
    · rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]
      simp [ih0, ih1, ha0]
      ring

open Polynomial in
theorem OMA.S_mo_217725.eval_zero_aux (r : ℕ) : (OMA.S_mo_217725.eulerian r).eval 0 = 1 := by
  induction r with
  | zero => simp [OMA.S_mo_217725.eulerian]
  | succ r ih => simp [OMA.S_mo_217725.eulerian, ih]

open Polynomial in
theorem OMA.S_mo_217725.eval_one_aux (r : ℕ) :
    (OMA.S_mo_217725.eulerian r).eval 1 = (r.factorial : ℂ) := by
  induction r with
  | zero => simp [OMA.S_mo_217725.eulerian]
  | succ r ih =>
    simp only [OMA.S_mo_217725.eulerian, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub, ih, Nat.factorial_succ]
    push_cast
    ring

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_217725.main := by
  intro n x ζ hζ hF
  set P := OMA.S_mo_217725.eulerian (2 * n + 1) with hPdef
  have hP0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact OMA.S_mo_217725.eval_zero_aux _
  have hP1 : P.eval 1 = ((2 * n + 1).factorial : ℂ) := OMA.S_mo_217725.eval_one_aux _
  have hfac : (((2 * n + 1).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hfactor : ∀ a b : ℂ, (1 - C a * X) * (1 - C b * X) =
      C 1 - C (a + b) * X + C (a * b) * X ^ 2 := by
    intro a b; simp only [map_add, map_mul, map_one]; ring
  refine ⟨?_, ?_, ?_⟩
  · have c1 := congrArg (fun f => f.coeff 1) hF
    have hR := (OMA.S_mo_217725.prod_coeff_aux Finset.univ
      (fun j => (1 - C (ζ j) * X) * (1 - C (ζ j)⁻¹ * X)) (by
        intro i _; rw [hfactor]; simp [coeff_X, coeff_C])).2
    have hL := (OMA.S_mo_217725.prod_coeff_aux (Finset.univ : Finset (Fin (2 * n + 2)))
      (fun _ => (1 - X : Polynomial ℂ)) (by intro i _; simp)).2
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hL
    rw [hR, Polynomial.coeff_sub, hL, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hP0] at c1
    simp only [hfactor] at c1
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_X_one] at c1
    simp only [Polynomial.coeff_one] at c1
    norm_num at c1
    rw [show ∑ j, (-(ζ j)⁻¹ + -ζ j) = -∑ j, (ζ j + (ζ j)⁻¹) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)] at c1
    simp only [Finset.sum_sub_distrib]
    simp
    linear_combination -c1
  · have e1 := congrArg (fun f => f.eval 1) hF
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_prod, sub_self, hP1] at e1
    rw [zero_pow (by omega)] at e1
    have : ∏ j, (ζ j + (ζ j)⁻¹ - 2) = (-1 : ℂ) ^ (n + 1) * ∏ j, ((1 - ζ j * 1) * (1 - (ζ j)⁻¹ * 1)) := by
      rw [← Fin.prod_const (n + 1) (-1 : ℂ), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      have := hζ j
      field_simp
      ring
    rw [this, ← e1]
    field_simp
    ring_nf
    rw [show n * 2 = 2 * n from by ring, pow_mul]
    norm_num
  · intro j
    have ej := congrArg (fun f => f.eval (ζ j)) hF
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_prod] at ej
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [inv_mul_cancel₀ (hζ j)]; ring)] at ej
    have hne : ζ j * P.eval (ζ j) ≠ 0 := by
      intro h0
      have h1 : (1 - ζ j) ^ (2 * n + 2) = 0 := by linear_combination ej + x ^ 2 * h0
      have h2 : ζ j = 1 := by
        have := pow_eq_zero_iff (n := 2 * n + 2) (by omega) |>.mp h1
        linear_combination -this
      rw [h2, one_mul, hP1] at h0
      exact hfac h0
    refine ⟨hne, ?_⟩
    rw [eq_div_iff hne]
    linear_combination -ej
