import OMAStatements.S_mo_503385
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_503385.main := by
  intro X _ _ _ u x hw hn
  by_cases hx : x = 0
  · subst x
    simpa [tendsto_iff_norm_sub_tendsto_zero] using hn
  have hp := norm_pos_iff.mpr hx
  obtain ⟨f, hf, hfx⟩ := exists_dual_vector ℝ x hp.ne'
  let v := fun n => ‖u n‖⁻¹ • u n
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by simp [y, norm_smul, abs_of_nonneg, hp.ne']
  have hfy : f y = 1 := by simp [y, hfx, hp.ne']
  have hpos : ∀ᶠ n in atTop, 0 < ‖u n‖ := hn.eventually_const_lt hp
  have hv : ∀ᶠ n in atTop, ‖v n‖ = 1 := by
    filter_upwards [hpos] with n hn'
    simp [v, norm_smul, abs_of_nonneg, hn'.ne']
  have hfv : Tendsto (fun n => f (v n)) atTop (𝓝 1) := by
    simpa [v, hfx, hp.ne'] using (hn.inv₀ hp.ne').mul (hw f)
  have hlim : Tendsto v atTop (𝓝 y) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, huc⟩ := exists_forall_sphere_dist_add_le_two_sub X hε
    have hlt : 1 - δ < 1 := by linarith
    filter_upwards [hv, hfv.eventually_const_lt hlt] with n hn' hfn
    rw [dist_eq_norm]
    by_contra! h
    have hb := huc hn' hy h
    have hf' := f.le_opNorm (v n + y)
    rw [map_add, hfy, hf, one_mul, Real.norm_eq_abs] at hf'
    have ha := le_abs_self (f (v n) + 1)
    linarith
  have heq : (fun n => ‖u n‖ • v n) =ᶠ[atTop] u := by
    filter_upwards [hpos] with n h
    simp [v, smul_smul, h.ne']
  have H := (hn.smul hlim).congr' heq
  simpa [y, smul_smul, hp.ne'] using H
