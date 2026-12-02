import OMAReductions.R_Irrational_irrational_e_plus_pi_R1
import Mathlib

/-! If `α = a / b` were rational, every nonzero `|q α - p| = |q a - p b| / b` would be at least
`1 / b`, so it could not be below `1 / (b + 1)`. -/

namespace OMA.Step_Irrational_irrational_e_plus_pi_R1_H1

theorem crit (α : ℝ) (h : ∀ n : ℕ, ∃ (p : ℤ) (q : ℕ), 0 < |(q : ℝ) * α - (p : ℝ)| ∧
    |(q : ℝ) * α - (p : ℝ)| < ((n : ℝ) + 1)⁻¹) : Irrational α := by
  unfold Irrational
  rintro ⟨r, rfl⟩
  obtain ⟨p, q, h0, h1⟩ := h r.den
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have e : (q : ℝ) * (r : ℝ) - p = (((q : ℤ) * r.num - p * r.den : ℤ) : ℝ) / r.den := by
    rw [Rat.cast_def]
    push_cast
    field_simp <;> ring
  rw [e, abs_div, abs_of_pos hd] at h0 h1
  have hm0 : ((q : ℤ) * r.num - p * r.den) ≠ 0 := by
    intro hz
    rw [hz] at h0
    simp at h0
  have h1' : (1 : ℝ) ≤ |(((q : ℤ) * r.num - p * r.den : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm0
  have h3 : (1 : ℝ) / r.den ≤ |(((q : ℤ) * r.num - p * r.den : ℤ) : ℝ)| / r.den :=
    div_le_div_of_nonneg_right h1' hd.le
  have h2 : ((r.den : ℝ) + 1)⁻¹ < 1 / r.den := by
    rw [one_div]
    exact inv_strictAnti₀ hd (by linarith)
  linarith

end OMA.Step_Irrational_irrational_e_plus_pi_R1_H1

theorem OMA.solution : OMA.R_Irrational_irrational_e_plus_pi_R1.H1 :=
  OMA.Step_Irrational_irrational_e_plus_pi_R1_H1.crit _
