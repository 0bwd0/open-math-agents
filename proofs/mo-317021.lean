import OMAStatements.S_mo_317021
import Mathlib
open MeasureTheory Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_317021.main := by
  intro T hT _ a f _ hf hex he
  obtain ⟨c,b,hc,ha⟩ := hex
  let k := fun s : ℝ => Real.exp (b*s)
  let w := fun s : ℝ => Real.exp (-(b*s))
  let A := fun t : ℝ => ∫ s in (0:ℝ)..t, k s
  let F := fun t : ℝ => ∫ s in (0:ℝ)..t, w s * f s
  have ck : Continuous k := by dsimp [k]; fun_prop
  have cw : Continuous w := by dsimp [w]; fun_prop
  have hk (x : ℝ) : 0 < k x := Real.exp_pos _
  have hwk (x : ℝ) : w x * k x = 1 := by simp [w,k,Real.exp_neg,Real.exp_ne_zero]
  have hi : IntegrableOn f (Ioc 0 T) := hf.integrable (by norm_num)
  have hif : IntervalIntegrable f volume 0 T := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hi
  have hwi : IntervalIntegrable (fun s => w s * f s) volume 0 T := hif.continuousOn_mul cw.continuousOn
  have cA : Continuous A := intervalIntegral.continuous_primitive (fun x y => ck.intervalIntegrable x y) 0
  have cF : ContinuousOn F (Icc 0 T) := by simpa [F,uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval' hwi left_mem_uIcc
  have pos (t : ℝ) (ht : 0 < t) : 0 < A t := intervalIntegral.intervalIntegral_pos_of_pos_on (ck.intervalIntegrable 0 t) (fun x _ => hk x) ht
  have eqn : ∀ᵐ t ∂volume.restrict (Ioc 0 T), w t * f t = -F t / A t := by
    filter_upwards [he, ae_restrict_mem measurableSet_Ioc] with t he ht
    have hs (s : ℝ) (hs : s ∈ uIcc 0 t) : s ∈ Icc 0 t := by simpa [uIcc_of_le ht.1.le] using hs
    have e1 : (∫ s in (0:ℝ)..t, a s) = c * A t := by
      rw [← intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro s h; exact ha s ⟨(hs s h).1,(hs s h).2.trans ht.2⟩
    have e2 : (∫ s in (0:ℝ)..t, a (t-s)*f s) = (c*k t)*F t := by
      rw [← intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro s h
      change a (t-s) * f s = c * Real.exp (b*t) * (Real.exp (-(b*s)) * f s)
      rw [ha (t-s) ⟨sub_nonneg.mpr (hs s h).2, (sub_le_self _ (hs s h).1).trans ht.2⟩,mul_sub,Real.exp_sub,Real.exp_neg]; ring
    rw [e1,e2] at he
    apply (eq_div_iff (pos t ht.1).ne').2
    have he' : c * (f t * A t + k t * F t) = 0 := by linear_combination he
    have hz := (mul_eq_zero.mp he').resolve_left hc
    linear_combination w t * hz - F t * (hwk t)
  have derivF (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt F (-F t / A t) t := by
    apply intervalIntegral.integral_hasDerivAt_of_tendsto_ae_right
    · exact hwi.mono_set (by rw [uIcc_of_le ht.1.le,uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2.le)
    · exact ⟨_, Ioc_mem_nhds ht.1 ht.2,hwi.1.aestronglyMeasurable⟩
    · have hn : Ioc (0:ℝ) T ∈ 𝓝 t := Ioc_mem_nhds ht.1 ht.2
      have ee := (ae_restrict_iff' measurableSet_Ioc).1 eqn
      have ee' : (fun x => w x * f x) =ᶠ[𝓝 t ⊓ ae volume] (fun x => -F x / A x) := by
        filter_upwards [Filter.Eventually.filter_mono inf_le_right ee, Filter.Eventually.filter_mono inf_le_left hn] with x h hx using h hx
      have cont : ContinuousAt (fun x => -F x / A x) t := (cF.continuousAt (Icc_mem_nhds ht.1 ht.2)).neg.div cA.continuousAt (pos _ ht.1).ne'
      exact (cont.tendsto.mono_left inf_le_left).congr' ee'.symm
  have mono : AntitoneOn (fun t => F t * F t) (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (cF.mul cF)
    · intro x hx; rw [interior_Icc] at hx; exact ((derivF x hx).mul (derivF x hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx; rw [((derivF x hx).mul (derivF x hx)).deriv]; have hh := pos x hx.1; field_simp; nlinarith [sq_nonneg (F x)]
  filter_upwards [eqn, ae_restrict_mem measurableSet_Ioc] with t he ht
  have hm : F t * F t ≤ F 0 * F 0 := mono (left_mem_Icc.mpr hT.le) ⟨ht.1.le,ht.2⟩ ht.1.le
  have h0 : F 0 = 0 := by simp [F]
  rw [h0] at hm
  have hz : F t = 0 := by nlinarith [sq_nonneg (F t)]
  simpa [hz,w,Real.exp_ne_zero] using he
