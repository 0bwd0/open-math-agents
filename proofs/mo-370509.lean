import OMAStatements.S_mo_370509
import Mathlib
open OMA.S_mo_370509

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370509.main) := by
  intro h
  let v : Fin 4 → ℕ := ![2,4,5,7]
  let a : Fin 4 → ℝ := fun i => (v i : ℝ) * Real.pi
  have hm : StrictMono v := by decide
  have hp : ∀ i, 0 < v i := by decide
  have ha : StrictMono a := fun i j hij => mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (hm hij)) Real.pi_pos
  have hb : ∀ i, 0 < a i := fun i => mul_pos (Nat.cast_pos.mpr (hp i)) Real.pi_pos
  apply h 4 (by decide) 0 a ha hb
  · simp [a, weight, Real.cos_nat_mul_pi, Fin.sum_univ_succ, v] <;> norm_num
  · simp [a, Real.sin_nat_mul_pi]
  · constructor
    · simp [a, weight, Real.cos_nat_mul_pi, Fin.sum_univ_succ, v] <;> ring
    · simp [a, Real.sin_nat_mul_pi]
