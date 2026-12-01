import OMAStatements.S_mo_414620
import Mathlib
open OMA.S_mo_414620 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_414620.main := by
  intro k n μ inst φ hφ U ho hc hz closed
  have base : μ ∈ family μ φ U := by
    refine ⟨inst, 1, zero_lt_one, 0, hz, ?_⟩
    simp
  have atoms (a : Space k) : Measure.dirac a ∈ family μ φ U := by
    have h := closed μ base (AffineMap.const ℝ (Space k) a)
    change (μ.map (fun _ => a)) ∈ family μ φ U at h
    simpa [Measure.map_const] using h
  have equivμ (a : Space k) : μ ≪ Measure.dirac a := by
    obtain ⟨_, C, hC, x, hx, he⟩ := atoms a
    rw [he]
    apply withDensity_absolutelyContinuous'
    · fun_prop
    · filter_upwards with z
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos hC (Real.exp_pos _)))
  obtain ⟨_, C, hC, x, hx, he⟩ := atoms 1
  have hac : Measure.dirac (1 : Space k) ≪ μ := by
    rw [he]
    apply withDensity_absolutelyContinuous
  have bad := hac.trans (equivμ 0)
  have hzero : Measure.dirac (0 : Space k) {(1 : Space k)} = 0 := by simp [Measure.dirac_apply]
  have := bad hzero
  simpa [Measure.dirac_apply] using this
