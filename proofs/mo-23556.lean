import OMAStatements.S_mo_23556
import Mathlib

namespace OMA.P23556

open OMA.S_mo_23556

noncomputable def r : ℝ := (1/2 : ℝ) ^ (1/2 : ℝ)

theorem r_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _

theorem r_sq : r ^ 2 = 1/2 := by
  unfold r
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem r_lo : 7/10 < r := by nlinarith [r_pos, r_sq]
theorem r_hi : r < 71/100 := by nlinarith [r_pos, r_sq]

noncomputable def XX : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1, 1/2]]
def yy : Fin 2 → ℝ := ![2, 0]
noncomputable def bb : Fin 2 → ℝ := ![2 * r, 0]
noncomputable def cc : Fin 2 → ℝ := ![0, 8/5 * r]

theorem erase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
theorem erase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide

theorem li : LinearIndependent ℝ XX := by
  unfold XX
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  constructor <;> linarith

theorem half_pow : ((1:ℝ)/2) ^ (1/2 : ℝ) = r := rfl

theorem zero_pow' : (0:ℝ) ^ (1/2 : ℝ) = 0 := Real.zero_rpow (by norm_num)

theorem fb : ∀ i, coefficient XX yy 1 (1/2) bb i = bb i := by
  have hl := r_lo
  have hh := r_hi
  intro i
  fin_cases i
  · simp only [coefficient, Fin.sum_univ_two, XX, yy, bb]
    simp
    rw [show ((2:ℝ)-1)/2 = 1/2 by norm_num, show (2:ℝ)⁻¹ = 1/2 by norm_num, half_pow]
  · simp only [coefficient, Fin.sum_univ_two, XX, yy, bb]
    simp
    rw [abs_of_pos (by linarith : (0:ℝ) < 2 - 2 * r)]
    rw [max_eq_right (by linarith)]
    simp

theorem fc : ∀ i, coefficient XX yy 1 (1/2) cc i = cc i := by
  have hl := r_lo
  have hh := r_hi
  intro i
  fin_cases i
  · simp only [coefficient, Fin.sum_univ_two, XX, yy, cc]
    simp
    rw [abs_of_pos (by linarith : (0:ℝ) < 2 - 8/5 * r)]
    rw [max_eq_right (by linarith)]
    simp
  · simp only [coefficient, Fin.sum_univ_two, XX, yy, cc]
    simp
    rw [show ((2:ℝ)-1)/2 = 1/2 by norm_num, show (2:ℝ)⁻¹ = 1/2 by norm_num, half_pow]
    norm_num

end OMA.P23556

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_23556.main) := by
  intro h
  have := (h 2 1 OMA.P23556.XX OMA.P23556.yy 1 (1/2) OMA.P23556.li (by norm_num)
    (by norm_num)).2 _ _ OMA.P23556.fb OMA.P23556.fc
  have h0 := congrFun this 0
  have := OMA.P23556.r_pos
  simp [OMA.P23556.bb, OMA.P23556.cc] at h0
  linarith
