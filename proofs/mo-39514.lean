import OMAStatements.S_mo_39514
import Mathlib

open OMA.S_mo_39514 in
theorem OMA.mo39514_det (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (ω : ℂ) (hA : ∀ i, A i i ≠ 0) :
    (Lrel ω A).det = (1 - ω) ^ n := by
  have hL : (Dm A - ω • Em A).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp [Dm, Em, Matrix.diagonal_apply_ne _ (ne_of_lt hij'), not_lt.mpr (le_of_lt hij')]
  have hU : ((1 - ω) • Dm A + ω • Fm A).IsUpperTriangular := by
    intro i j hij
    have hij' : j < i := hij
    simp [Dm, Fm, Matrix.diagonal_apply_ne _ (ne_of_gt hij'), not_lt.mpr (le_of_lt hij')]
  have h1 : (Dm A - ω • Em A).det = ∏ i, A i i := by
    rw [Matrix.det_of_isLowerTriangular _ hL]
    simp [Dm, Em]
  have h2 : ((1 - ω) • Dm A + ω • Fm A).det = (1 - ω) ^ n * ∏ i, A i i := by
    rw [Matrix.det_of_isUpperTriangular hU]
    simp [Dm, Fm, Finset.prod_mul_distrib]
  have hp : (∏ i, A i i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hA i)
  unfold Lrel
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, h1, h2, Ring.inverse_eq_inv']
  field_simp

theorem OMA.mo39514_prod (s : Multiset ℂ) (h : ∀ μ ∈ s, ‖μ‖ < 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    exact mul_le_one₀ (le_of_lt (h a (Multiset.mem_cons_self a s))) (norm_nonneg _)
      (ih (fun μ hμ => h μ (Multiset.mem_cons_of_mem hμ)))

open OMA.S_mo_39514 in
theorem OMA.solution : type_of% @OMA.S_mo_39514.main := by
  intro n A ω hA
  have hdet := OMA.mo39514_det n A ω hA
  refine ⟨hdet, ?_⟩
  intro hn hroots
  have hdeg : (Lrel ω A).charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic _).ne_zero,
      Matrix.charpoly_natDegree_eq_dim]
    simp; omega
  obtain ⟨μ0, hμ0⟩ := IsAlgClosed.exists_root _ hdeg
  have hmem : μ0 ∈ (Lrel ω A).charpoly.roots :=
    (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hμ0
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
  have hprod := Matrix.det_eq_prod_roots_charpoly (Lrel ω A)
  rw [hdet, ht, Multiset.prod_cons] at hprod
  have hlt : ‖(1 - ω) ^ n‖ < 1 := by
    rw [hprod, norm_mul]
    have h0 : ‖μ0‖ < 1 := hroots μ0 hmem
    have h1 : ‖t.prod‖ ≤ 1 := OMA.mo39514_prod t (fun μ hμ => hroots μ (by
      rw [ht]; exact Multiset.mem_cons_of_mem hμ))
    calc ‖μ0‖ * ‖t.prod‖ ≤ ‖μ0‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact h0
  rw [norm_pow, norm_sub_rev] at hlt
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp hlt

