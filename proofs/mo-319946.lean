import OMAStatements.S_mo_319946
import Mathlib

open OMA.S_mo_319946

private def quad (b x : ℝ) := x^2 + b*x

private theorem gapQuad (b x z a : ℝ) : Gap (quad b) 2 2 a x z := by
  unfold Gap quad
  simp only [smul_eq_mul, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  apply le_of_eq
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319946.main) := by
  intro h
  obtain ⟨c, _, hc⟩ := h ℝ (quad 0) (quad 2) 2 2 (by norm_num) (by norm_num)
    (fun x z a _ => ⟨2, le_rfl, gapQuad 0 x z a, gapQuad 2 x z a⟩) (by
      intro x
      simpa [quad, Real.norm_eq_abs, abs_mul] using (abs_nonneg x))
  have h₁ : IsConjGrad (quad 0) 0 0 := by
    intro x
    simp [quad, sq_nonneg]
  have h₂ : IsConjGrad (quad 2) 0 (-1) := by
    intro x
    simp [quad]
    nlinarith [sq_nonneg (x+1)]
  have hh := hc 0 0 (-1) h₁ h₂
  norm_num at hh
