import OMAStatements.S_mo_88611
import Mathlib

open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_88611.main) := by
  intro h
  obtain ⟨L, R, hLR⟩ := h (fun _ _ => 1) (by
    intro f hf x hx
    have hf' : ContinuousOn f (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hf
    simpa using (hf'.intervalIntegrable (a := 0) (b := 1) (μ := volume)))
  let f : ℝ → ℝ := fun v => max (v - 1/2) 0
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hp : 0 < ∫ v in (0 : ℝ)..1, f v := by
    apply intervalIntegral.integral_pos (by norm_num) hf.continuousOn
    · intro v hv; exact le_max_right _ _
    · refine ⟨1, by constructor <;> norm_num, ?_⟩
      norm_num [f]
  have hz (u : ℝ) : (∫ v in (0 : ℝ)..(1/2), R u v * f v) = 0 := by
    calc
      _ = ∫ v in (0 : ℝ)..(1/2), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hv
        simp only [f, max_eq_right (sub_nonpos.mpr hv.2), mul_zero]
      _ = 0 := by simp
  have he := (hLR f hf.continuousOn (1/2) (by constructor <;> norm_num)).2.2
  simp only [one_mul, hz, mul_zero, intervalIntegral.integral_const, smul_zero] at he
  exact hp.ne' he
