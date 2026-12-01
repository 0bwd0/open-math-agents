import OMAStatements.S_mo_431657
import Mathlib

open OMA.S_mo_431657

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431657.main) := by
  intro h
  let b : Fin 5 → ℝ := ![0, 1, 1, 2, 0]
  let A : Fin 5 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![!![1,0;0,0], !![0,1;0,0], !![0,0;1,0], !![0,1;1,0], !![0,1;-1,0]]
  obtain ⟨x,y,H⟩ := h 5 2 2 (by decide) (by decide) (by decide) b A
  have form (u v : Fin 2 → ℝ) : loss b A u v = (u 0 * v 0)^2 + (1-u 0*v 1)^2 + (1-u 1*v 0)^2 + (2-u 0*v 1-u 1*v 0)^2 + (u 0*v 1-u 1*v 0)^2 := by
    simp [loss,b,A,Fin.sum_univ_succ, Matrix.cons_val_succ] <;> ring
  let r := loss b A x y
  have hr : 0 < r := by
    change 0 < loss b A x y
    rw [form]
    by_contra! hn
    have hz : x 0 * y 0 = 0 := by nlinarith [sq_nonneg (1-x 0*y 1), sq_nonneg (1-x 1*y 0), sq_nonneg (2-x 0*y 1-x 1*y 0), sq_nonneg (x 0*y 1-x 1*y 0), sq_nonneg (x 0*y 0)]
    rcases mul_eq_zero.mp hz with hx | hy
    · rw [hx] at hn
      simp at hn
      nlinarith [sq_nonneg (1-x 1*y 0), sq_nonneg (2-x 1*y 0), sq_nonneg (x 1*y 0)]
    · rw [hy] at hn
      simp at hn
      nlinarith [sq_nonneg (1-x 0*y 1), sq_nonneg (2-x 0*y 1), sq_nonneg (x 0*y 1)]
  let t := min 1 r / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by dsimp [t]; linarith [min_le_left (1:ℝ) r]
  have htr : t < r := by dsimp [t]; linarith [min_le_right (1:ℝ) r]
  have hh := H ![t,1] ![1,t⁻¹]
  change r ≤ _ at hh
  rw [form] at hh
  simp [ne_of_gt ht] at hh
  nlinarith [mul_pos ht (sub_pos.mpr ht1)]
