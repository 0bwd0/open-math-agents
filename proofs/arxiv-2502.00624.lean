import OMAStatements.S_arxiv_2502_00624
import Mathlib

namespace W287A
open Matrix

theorem powz {K : Type} [Field K] {m : ℕ} (L : Matrix (Fin m) (Fin m) K)
    (hL : ∀ i j, i ≤ j → L i j = 0) : ∀ k : ℕ, ∀ i j : Fin m, (i : ℕ) < j + k → (L ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j h
    simp only [pow_zero]
    rw [Matrix.one_apply_ne]
    intro e; subst e; omega
  | succ k ih =>
    intro i j h
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l ≤ j
    · rw [hL l j hl, mul_zero]
    · rw [ih i l (by rw [not_le] at hl; have : (j : ℕ) < l := hl; omega), zero_mul]

theorem geo {K : Type} [Field K] {m : ℕ} (L : Matrix (Fin m) (Fin m) K)
    (hL : ∀ i j, i ≤ j → L i j = 0) : (1 + L) * ∑ k ∈ Finset.range m, (-L) ^ k = 1 := by
  have h0 : L ^ m = 0 := by
    ext i j
    rw [powz L hL m i j (by have := i.2; omega)]
    rfl
  have := mul_neg_geom_sum (-L) m
  rw [sub_neg_eq_add, neg_pow, h0, mul_zero, sub_zero] at this
  exact this

end W287A

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_00624.main := by
  intro K _ m L d hL hd
  simp only
  refine ⟨Matrix.inv_eq_right_inv (W287A.geo L hL), ?_⟩
  have hDi : (diagonal d)⁻¹ = diagonal (fun i => (d i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [hd i]
    · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hL' : ∀ i j, i ≤ j → ((diagonal d)⁻¹ * L) i j = 0 := by
    intro i j h
    rw [hDi, diagonal_mul, hL i j h, mul_zero]
  apply Matrix.inv_eq_right_inv
  have hDD : diagonal d * (diagonal d)⁻¹ = 1 := by
    rw [hDi, diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [hd i]
    · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have e : diagonal d + L = diagonal d * (1 + (diagonal d)⁻¹ * L) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc, hDD, Matrix.one_mul]
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + _), W287A.geo _ hL', Matrix.one_mul, hDD]
