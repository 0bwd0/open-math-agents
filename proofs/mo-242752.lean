import OMAStatements.S_mo_242752
import Mathlib

open Matrix

private lemma cardCount {P : Type} [Fintype P] [DecidableEq P] (s : Finset P) :
    (s.card : ℝ) = ∑ p : P, if p ∈ s then 1 else 0 := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_242752.main := by
  intro P I _ _ _ _ _ A hA
  classical
  let B : Matrix I P ℝ := fun i p => if p ∈ A i then 1 else 0
  let G : Matrix I I ℤ := fun i j => (A i ∩ A j).card
  have hG : (Int.castRingHom ℝ).mapMatrix G = B * B.transpose := by
    ext i j
    change (((((A i ∩ A j).card : ℕ) : ℤ) : ℝ)) = (B * B.transpose) i j
    rw [Int.cast_natCast, Matrix.mul_apply, cardCount]
    apply Finset.sum_congr rfl
    intro p _
    rw [Matrix.transpose_apply]
    by_cases hi : p ∈ A i <;> by_cases hj : p ∈ A j <;> simp [B, hi, hj]
  have hr : (B * B.transpose).rank = B.rank := by
    simpa using Matrix.rank_transpose_mul_self B.transpose
  have hc {J : Type} [Fintype J] (C : Matrix I J ℝ) : LinearIndependent ℝ C.row ↔ C.rank = Fintype.card I := by
    rw [Matrix.rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span]
    exact eq_comm
  have hd := Matrix.det_apply G
  change LinearIndependent ℝ B.row ↔ (∑ σ : Equiv.Perm I, Equiv.Perm.sign σ • ∏ i, G (σ i) i) ≠ 0
  rw [← hd, hc B, ← hr, ← hc, Matrix.linearIndependent_rows_iff_isUnit, ← hG, Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_iff_ne_zero]
  simp
