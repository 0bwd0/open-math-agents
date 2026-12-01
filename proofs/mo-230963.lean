import OMAStatements.S_mo_230963
import Mathlib

open Set MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_230963.main := by
  intro α lam ha hl M
  let k := Real.sqrt lam
  have hk : 0 < k := Real.sqrt_pos.2 hl
  have hk2 : k ^ 2 = lam := Real.sq_sqrt hl.le
  have hcont : Continuous (fun t : ℝ => (|M| + 2) * k * Real.sinh (k*t)) := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (|M| + 2) * k * Real.sinh (k*t) < α := by
    apply (hcont.continuousAt.eventually (Iio_mem_nhds (by simpa using ha)))
  obtain ⟨s, hs, hsmall⟩ := hev.exists_mem
  obtain ⟨a,b,hz,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  have hr : 0 < b / 2 := by linarith [hz.2]
  let r := b / 2
  have hrs : r ∈ s := hab ⟨lt_trans hz.1 hr, by dsimp [r]; linarith [hz.2]⟩
  have hsinh : 0 < Real.sinh (k*r) := Real.sinh_pos_iff.mpr (mul_pos hk hr)
  let c := α / (k * Real.sinh (k*r))
  have hc : 0 < c := div_pos ha (mul_pos hk hsinh)
  have hc' : c * k * Real.sinh (k*r) = α := by dsimp [c]; field_simp
  let u := fun x : ℝ => c * Real.cosh (k*x)
  let v := fun x : ℝ => c*k * Real.sinh (k*x)
  have dk (x : ℝ) : HasDerivAt (fun y : ℝ => k*y) k x := by simpa using (hasDerivAt_id x).const_mul k
  have du (x : ℝ) : HasDerivAt u (v x) x := by
    apply (((Real.hasDerivAt_cosh (k*x)).comp x (dk x)).const_mul c).congr_deriv
    dsimp [v]; ring
  have dv (x : ℝ) : HasDerivAt v (lam*u x) x := by
    apply (((Real.hasDerivAt_sinh (k*x)).comp x (dk x)).const_mul (c*k)).congr_deriv
    dsimp [u]; rw [← hk2]; ring
  have vr : v r = α := hc'
  have vl : v (-r) = -α := by simp [v, Real.sinh_neg, ← hc']
  refine ⟨r,u,hr,by dsimp [u]; fun_prop, ?_, ?_⟩
  · intro φ hφ _
    have hv : ContDiff ℝ 1 v := by dsimp [v]; fun_prop
    have hA : AbsolutelyContinuousOnInterval v (-r) r := hv.contDiffOn.absolutelyContinuousOnInterval
    have h := (hA.mul hφ).integral_deriv_eq_sub
    calc
      _ = ∫ x in (-r)..r, deriv (v * φ) x := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hφ.ae_differentiableAt] with x hx hmem
        rw [(du x).deriv, deriv_mul (dv x).differentiableAt (hx (uIoc_subset_uIcc hmem)), (dv x).deriv]
        ring
      _ = _ := by rw [h]; simp [vr,vl]; ring
  · intro x _
    have hcM : |M| + 2 < c := (lt_div_iff₀ (mul_pos hk hsinh)).2 (by linarith only [hsmall r hrs])
    have hcosh := mul_le_mul_of_nonneg_left (Real.one_le_cosh (k*x)) hc.le
    dsimp [u]; linarith [le_abs_self M]
