import OMAStatements.S_mo_454227
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454227.main) := by
  intro h
  obtain ⟨x, w, hk⟩ := h 3 (by norm_num)
  have h0 := hk 0 (by norm_num)
  have h1 := hk 1 (by norm_num)
  have h2 := hk 2 (by norm_num)
  have h3 := hk 3 (by norm_num)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  have key : x 0 ^ 2 = 1 / 3 := by
    linear_combination (3/2 * x 0) * (h3 - (x 0 + x 1) * h2 + x 0 * x 1 * h1) + (1/2) * (h2 - (x 0 + x 1) * h1 + x 0 * x 1 * h0)
  have hirr : Irrational (Real.sqrt 3) := Nat.Prime.irrational_sqrt (by norm_num)
  apply hirr
  refine ⟨|3 * x 0|, ?_⟩
  have hr : ((x 0 : ℚ) : ℝ) ^ 2 = 1 / 3 := by
    have := congrArg (fun q : ℚ => (q : ℝ)) key
    push_cast at this
    exact this
  rw [Rat.cast_abs, Rat.cast_mul, Rat.cast_ofNat]
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  rw [mul_pow, hr]; norm_num
