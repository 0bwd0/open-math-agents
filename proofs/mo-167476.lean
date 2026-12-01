import OMAStatements.S_mo_167476
import Mathlib
open MeasureTheory Set OMA.S_mo_167476
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_167476.main := by
  intro p u hp hu hpn hun a b c d M hab hcd hps hus hM
  have outside (w : ℝ) (hw : w ∉ Icc (a+c) (b+d)) : obs p u w = 0 := by
    unfold obs
    have h (x : ℝ) : p x * u (w-x) = 0 := by
      by_cases hx : x ∈ Icc a b
      · have hz : w-x ∉ Icc c d := by
          intro hz
          exact hw ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩
        simp [hus _ hz]
      · simp [hps _ hx]
    simp [h]
  have bound (w : ℝ) : (∫⁻ x, (u (w-x) / obs p u w)^2 * p x * obs p u w) ≤ (M : ℝ≥0∞) := by
    set q := obs p u w with hq
    by_cases h0 : q = 0
    · simp [h0]
    by_cases ht : q = ∞
    · simp [ht]
    have hcalc (x : ℝ) : (u (w-x) / q)^2 * p x * q ≤ (p x * u (w-x)) * ((M : ℝ≥0∞) * q⁻¹) := by
      calc
        _ = (u (w-x) / q * q) * (u (w-x) / q) * p x := by rw [pow_two]; ac_rfl
        _ = (p x * u (w-x)) * (u (w-x) * q⁻¹) := by rw [ENNReal.div_mul_cancel h0 ht, div_eq_mul_inv]; ac_rfl
        _ ≤ _ := by gcongr; exact hM _
    calc
      _ ≤ _ := lintegral_mono hcalc
      _ = q * ((M : ℝ≥0∞) * q⁻¹) := by
        rw [lintegral_mul_const]; rfl
        exact hp.mul (hu.comp (measurable_const.sub measurable_id))
      _ = M := by rw [mul_left_comm, ENNReal.mul_inv_cancel h0 ht, mul_one]
  have h : kernelEnergy p u ≤ (M : ℝ≥0∞) * ENNReal.ofReal ((b+d)-(a+c)) := by
    unfold kernelEnergy
    calc
      _ ≤ ∫⁻ w, (Icc (a+c) (b+d)).indicator (fun _ => (M : ℝ≥0∞)) w := by
        apply lintegral_mono
        intro w
        by_cases hw : w ∈ Icc (a+c) (b+d)
        · simpa [hw] using bound w
        · simp [hw, outside w hw]
      _ = _ := by rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
  exact ⟨h, lt_of_le_of_lt h (ENNReal.mul_lt_top (by simp) (by simp))⟩
