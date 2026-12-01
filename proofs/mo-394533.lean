import OMAStatements.S_mo_394533
import Mathlib
open Set Filter Topology
open OMA.S_mo_394533
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394533.main) := by
  intro H
  obtain ⟨f, ⟨hs, he, ht⟩, -⟩ := H 1 (by decide) 2 (by norm_num)
  norm_num [iteratedDeriv_one, Real.rpow_natCast] at he ht
  let F := fun x : ℝ => f x * Real.exp (x^3 / 3)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt F 0 x := by
    have hf := ((hs.differentiableOn (by norm_num)) x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)
    have hg : HasDerivAt (fun t : ℝ => t^3 / 3) (x^2) x := by
      have h := ((hasDerivAt_id x).pow 3).div_const 3
      exact h.congr_deriv (by simp [id])
    apply (hf.hasDerivAt.mul hg.exp).congr_deriv
    rw [he x hx]; ring
  have hc (x : ℝ) (hx : 1 < x) : F x = F 1 := by
    obtain ⟨c, hc, hv⟩ := exists_deriv_eq_slope F hx (fun t ht => (hd t (by have := ht.1; linarith)).continuousAt.continuousWithinAt) (fun t ht => (hd t (by have := ht.1; linarith)).differentiableAt.differentiableWithinAt)
    rw [(hd c (by have := hc.1; linarith)).deriv] at hv
    have := (div_eq_zero_iff.mp hv.symm).resolve_right (by linarith)
    linarith
  have hl := ht.mul tendsto_inv_atTop_zero
  rw [mul_zero] at hl
  have hF : Tendsto F atTop (𝓝 0) := by
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    dsimp [F]
    rw [neg_div, Real.exp_neg, Real.rpow_neg_one]
    field_simp
  have hconst : Tendsto (fun _ : ℝ => F 1) atTop (𝓝 0) := by
    apply hF.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact hc x hx
  have hzero : F 1 = 0 := (tendsto_nhds_unique hconst tendsto_const_nhds).symm
  have hz : ∀ᶠ x : ℝ in atTop, f x = 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have h := (hc x hx).trans hzero
    dsimp [F] at h
    exact (mul_eq_zero.mp h).resolve_right (Real.exp_ne_zero _)
  have hbad := ht.congr' (f₂ := fun _ : ℝ => (0 : ℝ)) (by filter_upwards [hz] with x hx; simp [hx])
  exact one_ne_zero (tendsto_nhds_unique hbad tendsto_const_nhds)
