import OMAStatements.S_mo_151040
import Mathlib

open OMA.S_mo_151040

private theorem avgStep (a : ℝ) (t : ℕ) (f : ℕ → ℝ) : avg a (t+1) f = (1-a)*avg a t f + a*f (t+1) := by
  unfold avg
  rw [Finset.sum_range_succ, mul_add, Finset.mul_sum, pow_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  have h : (∑ k ∈ Finset.range t, a * (1-a)^(t-k) * f (k+1)) = ∑ k ∈ Finset.range t, (1-a) * (a * (1-a)^(t-1-k) * f (k+1)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [show t-k = (t-1-k)+1 by omega, pow_succ]
    ring
  rw [h]
  ring

private theorem quadUpdate {n : ℕ} (a : ℝ) (m y v : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    quad (update a m y C) v = (1-a)*quad C v + a*(1-a)*(∑ i, v i*(y i-m i))^2 := by
  unfold quad update
  rw [pow_two, ← mul_assoc]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem OMA.solution : type_of% @OMA.S_mo_151040.main := by
  intro n hn a ha hb x t
  have hm (s i) : mean a x (s+1) i = (1-a)*mean a x s i + a*x (s+1) i := avgStep _ _ _
  have hr (s i j) : moment a x (s+1) i j = (1-a)*moment a x s i j + a*x (s+1) i*x (s+1) j := by
    unfold moment
    rw [avgStep]
    ring
  have hc (s) : cov a x (s+1) = update a (mean a x s) (x (s+1)) (cov a x s) := by
    ext i j
    simp only [cov, update, hr, hm]
    ring
  refine ⟨hm t, hr t, hc t, ?_⟩
  intro v
  induction t with
  | zero => simp [quad, cov, mean, moment, avg]
  | succ t ih =>
    rw [hc, quadUpdate]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hb) ih) (mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hb)) (sq_nonneg _))
