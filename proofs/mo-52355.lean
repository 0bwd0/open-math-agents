import OMAStatements.S_mo_52355
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_52355.main := by
  intro q h0 h1 h2
  unfold OMA.S_mo_52355.qint
  have hq2 : q ^ 2 - 1 ≠ 0 := by
    intro h
    have : (q - 1) * (q + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h1 (by linarith)
    · exact h2 (by linarith)
  have hpos : 0 < q ^ 2 := by positivity
  have h4 : 1 - q ^ 2 + q ^ 4 ≠ 0 := by nlinarith [sq_nonneg (q ^ 2 - 1)]
  have h12 : q ^ 12 - 1 ≠ 0 := by
    have : q ^ 12 - 1 = (q ^ 2 - 1) * (q ^ 10 + q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1) := by ring
    rw [this]
    exact mul_ne_zero hq2 (by positivity)
  have h6 : q ^ 6 - 1 ≠ 0 := by
    have : q ^ 6 - 1 = (q ^ 2 - 1) * (q ^ 4 + q ^ 2 + 1) := by ring
    rw [this]
    exact mul_ne_zero hq2 (by positivity)
  have e1 : q - q⁻¹ = (q ^ 2 - 1) / q := by field_simp
  have e6 : q ^ 6 - (q ^ 6)⁻¹ = (q ^ 12 - 1) / q ^ 6 := by field_simp
  have e2 : q ^ 2 - (q ^ 2)⁻¹ = (q ^ 4 - 1) / q ^ 2 := by field_simp
  have e3 : q ^ 3 - (q ^ 3)⁻¹ = (q ^ 6 - 1) / q ^ 3 := by field_simp
  rw [e1, e6, e2, e3]
  have h4' : q ^ 4 - 1 = (q ^ 2 - 1) * (q ^ 2 + 1) := by ring
  rw [div_eq_div_iff (div_ne_zero (div_ne_zero h12 (pow_ne_zero _ h0)) (div_ne_zero hq2 h0)) h4]
  field_simp
  ring
