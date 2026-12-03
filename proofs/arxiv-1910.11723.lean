import OMAStatements.S_arxiv_1910_11723
import Mathlib

open OMA.S_arxiv_1910_11723 MvPolynomial

private lemma pderiv_uSum {m : ℕ} (α : Fin m) (B : Finset (Fin m)) :
    pderiv α (uSum B) = C (delta α B) := by
  unfold uSum delta
  rw [map_sum]
  simp_rw [pderiv_X]
  by_cases hα : α ∈ B
  · rw [if_pos hα, map_one, Finset.sum_eq_single α]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd hα h
  · rw [if_neg hα, map_zero, Finset.sum_eq_zero]
    intro j hj
    have hne : j ≠ α := fun h => hα (h ▸ hj)
    simp [hne]

private lemma pderiv_Eop {m : ℕ} (k : ℝ) (α : Fin m) (f : MvPolynomial (Fin m) ℝ) :
    pderiv α (Eop k f) = pderiv α f + Eop k (pderiv α f) := by
  unfold Eop
  rw [map_sub, map_sum, Derivation.leibniz, pderiv_C, zero_mul, smul_eq_mul, add_zero]
  have hsum : ∑ i : Fin m, pderiv α (X i * pderiv i f) =
      pderiv α f + ∑ i : Fin m, X i * pderiv i (pderiv α f) := by
    have hterm : ∀ i : Fin m, pderiv α (X i * pderiv i f) =
        (if i = α then pderiv α f else 0) + X i * pderiv i (pderiv α f) := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, pderiv_comm]
      by_cases hi : i = α
      · subst hi; simp; ring
      · simp [hi]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11723.main := by
  intro n k A B α f
  constructor
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_uSum, pderiv_Eop]
    ring
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_uSum]
    ring
