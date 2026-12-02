import OMAStatements.S_arxiv_1912_12369
import Mathlib

open OMA.S_arxiv_1912_12369

private lemma fact_add_eq_mul_prod (a d : ℕ) :
    (a + d).factorial = a.factorial * ∏ j ∈ Finset.range d, (a + 1 + j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, ih, Finset.prod_range_succ]
    ring

private lemma alt_choose_pow_eq_zero : ∀ (l k : ℕ), k < l →
    ∑ u ∈ Finset.range (l + 1), (-1 : ℝ) ^ u * (l.choose u : ℝ) * (u : ℝ) ^ k = 0 := by
  intro l
  induction l with
  | zero => intro k hk; omega
  | succ l ih =>
    intro k hk
    cases k with
    | zero =>
      have h := add_pow (-1 : ℝ) 1 (l + 1)
      simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero l), one_pow, mul_one] at h
      simp only [pow_zero, mul_one]
      exact h.symm
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero m), mul_zero, add_zero]
      have hterm : ∀ v ∈ Finset.range (l + 1),
          (-1 : ℝ) ^ (v + 1) * ((l + 1).choose (v + 1) : ℝ) * ((v + 1 : ℕ) : ℝ) ^ (m + 1) =
          -((l + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ v * (l.choose v : ℝ) * ((v : ℝ) + 1) ^ m) := by
        intro v _
        have hch : ((l + 1).choose (v + 1) : ℝ) * ((v + 1 : ℕ) : ℝ) =
            ((l + 1 : ℕ) : ℝ) * (l.choose v : ℝ) := by
          have := Nat.add_one_mul_choose_eq l v
          exact_mod_cast this.symm
        rw [pow_succ (-1 : ℝ) v, pow_succ (((v + 1 : ℕ) : ℝ)) m]
        push_cast at hch ⊢
        linear_combination (-1 : ℝ) ^ v * ((v : ℝ) + 1) ^ m * (-hch)
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      suffices hinner : ∑ v ∈ Finset.range (l + 1),
          (-1 : ℝ) ^ v * (l.choose v : ℝ) * ((v : ℝ) + 1) ^ m = 0 by
        rw [hinner, mul_zero]
      have hexp : ∀ v ∈ Finset.range (l + 1),
          (-1 : ℝ) ^ v * (l.choose v : ℝ) * ((v : ℝ) + 1) ^ m =
          ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * ((-1 : ℝ) ^ v * (l.choose v : ℝ) * (v : ℝ) ^ j) := by
        intro v _
        rw [add_pow (v : ℝ) 1 m, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j hj
      rw [← Finset.mul_sum, ih j (by simp only [Finset.mem_range] at hj; omega), mul_zero]

private lemma alt_choose_poly_eq_zero (l : ℕ) (P : Polynomial ℝ) (hdeg : P.natDegree < l) :
    ∑ u ∈ Finset.range (l + 1), (-1 : ℝ) ^ u * (l.choose u : ℝ) * P.eval (u : ℝ) = 0 := by
  have heval : ∀ u ∈ Finset.range (l + 1),
      (-1 : ℝ) ^ u * (l.choose u : ℝ) * P.eval (u : ℝ) =
      ∑ k ∈ Finset.range l,
        P.coeff k * ((-1 : ℝ) ^ u * (l.choose u : ℝ) * (u : ℝ) ^ k) := by
    intro u _
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [Finset.sum_congr rfl heval, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  rw [← Finset.mul_sum, alt_choose_pow_eq_zero l k (Finset.mem_range.mp hk), mul_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_12369.main := by
  intro l hl
  let P : Polynomial ℝ :=
    ∏ j ∈ Finset.range (l - 1), (Polynomial.C ((l + 2 + j : ℕ) : ℝ) - Polynomial.X)
  have hdeg : P.natDegree < l := by
    have hle : P.natDegree ≤ ∑ j ∈ Finset.range (l - 1),
        (Polynomial.C ((l + 2 + j : ℕ) : ℝ) - Polynomial.X).natDegree :=
      Polynomial.natDegree_prod_le _ _
    have h1 : ∀ j ∈ Finset.range (l - 1),
        (Polynomial.C ((l + 2 + j : ℕ) : ℝ) - Polynomial.X).natDegree ≤ 1 := by
      intro j _
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
      omega
    have hsum : ∑ j ∈ Finset.range (l - 1),
        (Polynomial.C ((l + 2 + j : ℕ) : ℝ) - Polynomial.X).natDegree ≤ l - 1 := by
      have hcard := Finset.sum_le_card_nsmul (Finset.range (l - 1))
        (fun j => (Polynomial.C ((l + 2 + j : ℕ) : ℝ) - Polynomial.X).natDegree) 1 h1
      simpa using hcard
    omega
  have hterm : ∀ u ∈ Finset.range (l + 1),
      (-1 : ℝ) ^ u * xi0 l u / (1 + (l : ℝ) - (u : ℝ)) =
      (1 / (l.factorial : ℝ)) * ((-1 : ℝ) ^ u * (l.choose u : ℝ) * P.eval (u : ℝ)) := by
    intro u hu
    have hul : u ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    have hPeval : P.eval (u : ℝ) =
        ∏ j ∈ Finset.range (l - 1), (((l - u + 1) + 1 + j : ℕ) : ℝ) := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      apply Finset.prod_congr rfl
      intro j _
      have hcast : ((l - u + 1 + 1 + j : ℕ) : ℝ) = ((l + 2 + j : ℕ) : ℝ) - (u : ℝ) := by
        have hsub : (l - u : ℕ) + u = l := Nat.sub_add_cancel hul
        have h1 : ((l - u : ℕ) : ℝ) + (u : ℝ) = (l : ℝ) := by exact_mod_cast hsub
        push_cast
        linarith
      exact hcast.symm
    have hfact : ((2 * l - u).factorial : ℝ) =
        ((l - u + 1).factorial : ℝ) * P.eval (u : ℝ) := by
      rw [hPeval]
      have h2lu : (l - u + 1) + (l - 1) = 2 * l - u := by omega
      have hf := fact_add_eq_mul_prod (l - u + 1) (l - 1)
      rw [h2lu] at hf
      exact_mod_cast hf
    have hch : (l.choose u : ℝ) * (u.factorial : ℝ) * ((l - u).factorial : ℝ) =
        (l.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hul
    have hfact_lu1 : ((l - u + 1).factorial : ℝ) =
        (1 + (l : ℝ) - (u : ℝ)) * ((l - u).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      have h1 : ((l - u + 1 : ℕ) : ℝ) = 1 + (l : ℝ) - (u : ℝ) := by
        have hsub : (l - u : ℕ) + u = l := Nat.sub_add_cancel hul
        have h2 : ((l - u : ℕ) : ℝ) + (u : ℝ) = (l : ℝ) := by exact_mod_cast hsub
        push_cast
        linarith
      rw [h1]
    have hden1 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hden2 : ((l - u).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hden3 : 1 + (l : ℝ) - (u : ℝ) ≠ 0 := by
      have : (u : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hul
      linarith
    unfold xi0
    push_cast
    rw [hfact, hfact_lu1]
    field_simp
    linear_combination (l.choose u : ℝ) * P.eval (u : ℝ) * hch
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, alt_choose_poly_eq_zero l P hdeg, mul_zero]
