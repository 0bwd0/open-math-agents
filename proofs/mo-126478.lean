import OMAStatements.S_mo_126478
import Mathlib
open MeasureTheory Filter Set Topology
open OMA.S_mo_126478

theorem OMA.solution : type_of% @OMA.S_mo_126478.main := by
  intro Ω m P hP X σ x₀ hX hc hi hs _ hp _ hb
  obtain ⟨b, hbi, hbl⟩ := hb
  have hm (t : ℝ) (ht : 0 < t) : AEStronglyMeasurable (fun ω => (avg X σ t ω)⁻¹) P := by
    have h : StronglyMeasurable (Function.uncurry (fun ω s => σ (X s ω) ^ 2)) := (hs.measurable.comp hX |>.pow_const 2).stronglyMeasurable
    simp only [avg, intervalIntegral.integral_of_le ht.le]
    exact (((measurable_const (a := t⁻¹)).mul (h.integral_prod_right (ν := volume.restrict (Ioc 0 t))).measurable).inv).aestronglyMeasurable
  have bound (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : ∀ᵐ ω ∂P, ‖(avg X σ t ω)⁻¹‖ ≤ (b ω ^ 2)⁻¹ := by
    filter_upwards [hc, hbl] with ω hw hb
    have hc' := (hs.comp hw).pow 2
    have H := intervalIntegral.integral_mono_on (μ := volume) ht.1.le (f := fun _ => b ω ^ 2) (g := fun s => σ (X s ω) ^ 2) (continuous_const.intervalIntegrable ..) (hc'.intervalIntegrable ..) (fun s h => by have := hb.2 s ⟨h.1, h.2.trans ht.2⟩; nlinarith [hb.1])
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at H
    have hA : b ω ^ 2 ≤ avg X σ t ω := by
      rw [avg, ← div_eq_inv_mul, le_div_iff₀ ht.1]; linarith
    have hbpos : 0 < b ω ^ 2 := sq_pos_of_pos hb.1
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hbpos.trans_le hA))]
    exact inv_anti₀ hbpos hA
  refine ⟨fun t ht => hbi.mono' (hm t ht.1) (bound t ht), ?_⟩
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have lim : ∀ᵐ ω ∂P, Tendsto (fun t => (avg X σ t ω)⁻¹) (𝓝[>] 0) (𝓝 ((σ x₀ ^ 2)⁻¹)) := by
    filter_upwards [hc, hi] with ω hw h0
    have c : Continuous (fun s => σ (X s ω) ^ 2) := (hs.comp hw).pow 2
    have d := (c.integral_hasStrictDerivAt 0 0).hasDerivAt.tendsto_slope_zero_right
    apply Filter.Tendsto.inv₀ _ (pow_ne_zero _ hp.ne')
    simpa [avg, smul_eq_mul, h0] using d
  simpa using tendsto_integral_filter_of_dominated_convergence (fun ω => (b ω ^ 2)⁻¹) (ev.mono (fun t ht => hm t ht.1)) (ev.mono bound) hbi lim
