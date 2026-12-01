import OMAStatements.S_mo_172547
import Mathlib

open OMA.S_mo_172547 MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172547.main) := by
  rintro ⟨C, hC, h⟩
  let one : CircleH1 := ⟨1, 0, integral_eq_zero_of_ae (Lp.coeFn_zero ℝ 2 arc)⟩
  have hz : ∀ᵐ x ∂arc, one.slope x = 0 := Lp.coeFn_zero ℝ 2 arc
  have hv (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : value one x = 1 := by
    have he : ∀ᵐ t ∂volume.restrict (Ioc 0 x), one.slope t = 0 :=
      ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hx.2)) hz
    simp only [value, intervalIntegral.integral_of_le hx.1.le]
    rw [integral_congr_ae he]
    simp [one]
  have hv' : ∀ᵐ x ∂arc, value one x = 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono hv
  have hn : hNorm one = 1 := by
    have he : (fun x => value one x ^ 2 + one.slope x ^ 2) =ᵐ[arc] fun _ => (1 : ℝ) := by
      filter_upwards [hz, hv'] with x hx hvx
      simp [hx, hvx]
    rw [hNorm, integral_congr_ae he]
    simp [arc]
  have ha (v : CircleH1) : weakA one v = 0 := by
    unfold weakA
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    simp [hx]
  have hd : dualNormA one ≤ 0 := by
    unfold dualNormA
    apply csSup_le
    · exact ⟨0, one, hn.le, (by simp [ha])⟩
    · rintro z ⟨v, _, rfl⟩
      simp [ha]
  have hc := h one
  rw [hn, mul_one] at hc
  linarith
