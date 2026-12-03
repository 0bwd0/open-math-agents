import OMAStatements.S_mo_482125
import Mathlib

open OMA.S_mo_482125

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482125.main) := by
  intro hmain
  refine hmain 1 (by norm_num) ⟨fun θ => 1 / (1 + θ), ?_, by norm_num, ?_⟩
  · intro θ hθ
    have hpos : 1 + θ ≠ 0 := by linarith
    have hd : HasDerivAt (fun t : ℝ => 1 / (1 + t)) (-(1 : ℝ) / (1 + θ) ^ 2) θ := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 θ := by
        simpa using (hasDerivAt_id θ).const_add 1
      simpa [one_div] using h1.inv hpos
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    field_simp [hpos]
    ring
  · have hd0 : HasDerivAt (fun t : ℝ => 1 / (1 + t)) (-(1 : ℝ) / (1 + 0) ^ 2) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
      simpa [one_div] using h1.inv (by norm_num)
    rw [hd0.deriv]
    norm_num
