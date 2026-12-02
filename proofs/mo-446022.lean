import OMAStatements.S_mo_446022
import Mathlib

open OMA.S_mo_446022 in
lemma w226_normE (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

lemma w226_pd : OMA.S_mo_446022.IsPositiveDefinite
    (fun x : EuclideanSpace ℝ (Fin 1) => Real.cos ‖x‖) := by
  intro n x
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, norm_sub_rev]
  · intro c
    have key : dotProduct (star c) (Matrix.mulVec (Matrix.of fun i j => Real.cos ‖x i - x j‖) c)
        = (∑ i, c i * Real.cos (x i 0)) ^ 2 + (∑ i, c i * Real.sin (x i 0)) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, w226_normE,
        PiLp.sub_apply, Real.cos_abs, Real.cos_sub, Finset.mul_sum]
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [key]; positivity

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446022.main) := by
  intro h
  have hpd := h 1 one_pos Real.cos (1/2) (by norm_num) (by norm_num)
    (by fun_prop) w226_pd
  let t : Fin 3 → ℝ := ![0, Real.pi ^ 2, 2 * Real.pi ^ 2]
  let p : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun k => EuclideanSpace.single 0 (t k)
  have hn : ∀ i j, ‖p i - p j‖ = |t i - t j| := by
    intro i j; rw [w226_normE]; simp [p]
  have h2 := (hpd 3 p).dotProduct_mulVec_nonneg ![1, 2, 1]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, hn, Fin.sum_univ_three] at h2
  have hpi := Real.pi_pos
  have r1 : (|Real.pi ^ 2| : ℝ) ^ (1/2 : ℝ) = Real.pi := by
    rw [abs_of_pos (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hpi.le]
  have r2 : (|2 * Real.pi ^ 2| : ℝ) ^ (1/2 : ℝ) = Real.sqrt 2 * Real.pi := by
    rw [abs_of_pos (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hpi.le]
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 2 < 2 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc : Real.cos (Real.sqrt 2 * Real.pi) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) ?_
    intro hc1
    have hlt1 : -(2 * Real.pi) < Real.sqrt 2 * Real.pi := by nlinarith
    have hlt2 : Real.sqrt 2 * Real.pi < 2 * Real.pi := by nlinarith
    have := (Real.cos_eq_one_iff_of_lt_of_lt hlt1 hlt2).1 hc1
    have : 0 < Real.sqrt 2 * Real.pi := by positivity
    linarith
  have e1 : |(0:ℝ) - Real.pi ^ 2| = |Real.pi ^ 2| := by rw [zero_sub, abs_neg]
  have e2 : |(0:ℝ) - 2 * Real.pi ^ 2| = |2 * Real.pi ^ 2| := by rw [zero_sub, abs_neg]
  have e3 : |Real.pi ^ 2 - 0| = |Real.pi ^ 2| := by rw [sub_zero]
  have e4 : |2 * Real.pi ^ 2 - 0| = |2 * Real.pi ^ 2| := by rw [sub_zero]
  have e5 : |Real.pi ^ 2 - 2 * Real.pi ^ 2| = |Real.pi ^ 2| := by
    rw [show Real.pi ^ 2 - 2 * Real.pi ^ 2 = -(Real.pi ^ 2) by ring, abs_neg]
  have e6 : |2 * Real.pi ^ 2 - Real.pi ^ 2| = |Real.pi ^ 2| := by
    rw [show 2 * Real.pi ^ 2 - Real.pi ^ 2 = Real.pi ^ 2 by ring]
  simp only [t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, sub_self, abs_zero, e1, e2, e3, e4, e5, e6, r1, r2,
    Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0), Real.cos_zero, Real.cos_pi] at h2
  linarith
