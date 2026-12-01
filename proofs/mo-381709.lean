import OMAStatements.S_mo_381709
import Mathlib
open OMA.S_mo_381709 MeasureTheory Set
open scoped ENNReal
private theorem cmp381 {d : ℕ} (φ : ℝ → ℝ) (u : X d → ℝ) (hu : Measurable u) (h0 : φ 0 = 0) (hm : MonotoneOn φ (Ici 0)) {r : ℝ} (hr : 0 < r) : modular φ u (2*r) ≤ series φ u r ∧ series φ u r ≤ modular φ u r := by
  classical
  let f := fun (n : ℤ) => (band u n).indicator (fun _ => ENNReal.ofReal (φ ((2:ℝ)^n/r)))
  have hb (n : ℤ) : MeasurableSet (band u n) := (measurableSet_le measurable_const hu.abs).inter (measurableSet_lt hu.abs measurable_const)
  have hf (n : ℤ) : Measurable (f n) := measurable_const.indicator (hb n)
  have he : series φ u r = ∫⁻ x, ∑' n, f n x := by
    rw [lintegral_tsum (fun n => (hf n).aemeasurable)]
    simp [f, series, lintegral_indicator, hb, lintegral_const]
  have hp (x : X d) : ENNReal.ofReal (φ (|u x|/(2*r))) ≤ (∑' n, f n x) ∧ (∑' n, f n x) ≤ ENNReal.ofReal (φ (|u x|/r)) := by
    by_cases hx : u x = 0
    · have hn (n : ℤ) : x ∉ band u n := by
        rintro ⟨h,_⟩
        simp only [hx, abs_zero] at h
        exact (not_lt_of_ge h) (zpow_pos (by norm_num) n)
      simp [f, hn, hx, h0]
    obtain ⟨k, hk, hk'⟩ := exists_mem_Ico_zpow (abs_pos.mpr hx) (by norm_num : (1:ℝ)<2)
    have hs : (∑' n, f n x) = ENNReal.ofReal (φ ((2:ℝ)^k/r)) := by
      rw [tsum_eq_single k]
      · exact indicator_of_mem (show x ∈ band u k from ⟨hk,hk'⟩) _
      · intro j hj
        apply indicator_of_notMem
        rintro ⟨hj1,hj2⟩
        rcases lt_or_gt_of_ne hj with h|h
        · exact (not_lt_of_ge (le_trans (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : j+1 ≤ k)) hk)) hj2
        · exact (not_lt_of_ge (le_trans (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : k+1 ≤ j)) hj1)) hk'
    rw [hs]
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)] at hk'
    simp only [zpow_one] at hk'
    constructor <;> apply ENNReal.ofReal_le_ofReal <;> apply hm
    all_goals try (rw [mem_Ici]; positivity)
    · rw [div_le_div_iff₀ (by positivity) hr]; nlinarith [mul_le_mul_of_nonneg_right hk'.le hr.le]
    · exact div_le_div_of_nonneg_right hk hr.le
  rw [he]; exact ⟨lintegral_mono (fun x => (hp x).1), lintegral_mono (fun x => (hp x).2)⟩
theorem OMA.solution : type_of% @OMA.S_mo_381709.main := by
  intro d hd φ h0 hpos hc hm hv hrat hz hi u hu hL
  have C := @cmp381 d φ u hu h0 hm
  obtain ⟨r,hr,hr'⟩ := hL
  have B (M : ℝ → ℝ≥0∞) : BddBelow {s : ℝ | 0 < s ∧ M s ≤ 1} := ⟨0, fun _ h => h.1.le⟩
  constructor
  · apply le_csInf (show ∃ s, 0 < s ∧ series φ u s ≤ 1 from ⟨r,hr,(C hr).2.trans hr'⟩)
    intro s hs
    have h := csInf_le (B (modular φ u)) (show 2*s ∈ {t : ℝ | 0 < t ∧ modular φ u t ≤ 1} from ⟨mul_pos (by norm_num) hs.1,(C hs.1).1.trans hs.2⟩)
    unfold OMA.S_mo_381709.gauge; linarith
  · apply le_csInf (show ∃ s, 0 < s ∧ modular φ u s ≤ 1 from ⟨r,hr,hr'⟩)
    intro s hs
    exact csInf_le (B _) ⟨hs.1,(C hs.1).2.trans hs.2⟩
