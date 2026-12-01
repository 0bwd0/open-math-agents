import OMAStatements.S_mo_310284
import Mathlib

open MeasureTheory OMA.S_mo_310284

theorem OMA.solution : type_of% @OMA.S_mo_310284.main := by
  intro D _ _ _ _ μ _ K _ _ hpos f hf
  constructor
  · intro heq
    have hid : ∀ x, f x * kernelOp μ K f x = -(f x ^ 2) := by
      intro x
      have hx : kernelOp μ K f x = -f x := by linarith [heq x]
      rw [hx]
      ring
    have h := hpos f hf
    simp only [hid, integral_neg] at h
    have hn : 0 ≤ᵐ[μ] (fun x => f x ^ 2) := Filter.Eventually.of_forall (fun x => sq_nonneg (f x))
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hf.integrable_sq).mp (le_antisymm (by linarith) (integral_nonneg_of_ae hn))
    funext x
    have hK : kernelOp μ K f x = 0 := by
      unfold kernelOp
      calc
        _ = ∫ _ : D, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hz] with y hy
          change f y ^ 2 = 0 at hy
          have hy' : f y = 0 := by nlinarith
          simp [hy']
        _ = 0 := by simp
    simpa [hK] using heq x
  · rintro rfl x
    simp [kernelOp]
