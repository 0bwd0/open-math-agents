import OMAStatements.S_mo_203109
import Mathlib
open OMA.S_mo_203109 MeasureTheory Set Filter Topology
open Real
private noncomputable abbrev T : ℝ := 2 * π
private def U : Set (V 2) := {v | v 0 ^ 2 + v 1 ^ 2 = 1} ∩ Metric.closedBall 0 1
private noncomputable def X (n : ℕ) (t : ℝ) : V 2 := ![sin (n*t) / n, (1-cos (n*t)) / n]
private noncomputable def W (n : ℕ) (t : ℝ) : V 2 := ![cos (n*t), sin (n*t)]
private noncomputable def C (z : V 2 × V 2) : ℝ := min 1 ‖z.1‖
private lemma cc : Continuous C := continuous_const.min continuous_fst.norm
private lemma ht : 0 < T := by unfold T; positivity
private lemma uc : IsCompact U := by
  apply (isCompact_closedBall _ _).inter_left
  apply isClosed_eq _ continuous_const
  fun_prop
private lemma xd (n : ℕ) (hn : 0 < n) (t : ℝ) : HasDerivAt (X n) (W n t) t := by
  apply hasDerivAt_pi.mpr
  have h := (hasDerivAt_id t).const_mul (n : ℝ)
  have h0 : (n:ℝ) ≠ 0 := by positivity
  intro i; fin_cases i
  · simpa [X,W, h0, mul_div_cancel_right₀] using (h.sin.div_const (n:ℝ))
  · simpa [X,W,h0] using (((hasDerivAt_const t (1:ℝ)).sub h.cos).div_const (n:ℝ))
private lemma wf (n : ℕ) (hn : 0 < n) : Feasible T 0 0 U Prod.snd (X n) (W n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ae_of_all _ (xd n hn)⟩
  · apply Continuous.measurable; apply continuous_pi; intro i; fin_cases i <;> simp [W] <;> fun_prop
  · intro t _; constructor
    · simpa [W,add_comm] using sin_sq_add_cos_sq (n*t)
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
      intro i; fin_cases i <;> simp [W, Real.norm_eq_abs, abs_cos_le_one, abs_sin_le_one]
  · apply ContDiffOn.absolutelyContinuousOnInterval
    apply ContDiff.contDiffOn; apply contDiff_pi.mpr; intro i; fin_cases i <;> simp [X] <;> fun_prop
  · ext i; fin_cases i <;> simp [X]
  · have e : (n:ℝ)*T = (2 * n : ℕ)*π := by push_cast; unfold T; ring
    have hs : sin ((n:ℝ)*T) = 0 := by rw [e,Real.sin_nat_mul_pi]
    have hc : cos ((n:ℝ)*T) = 1 := by rw [e,Real.cos_nat_mul_pi,pow_mul]; norm_num
    ext i; fin_cases i <;> simp [X,hs,hc]
private lemma small (n : ℕ) (hn : 0 < n) : cost T C (X n) (W n) ≤ T * (2 / n) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hc : Continuous (X n) := continuous_iff_continuousAt.mpr fun t => (xd n hn t).continuousAt
  unfold cost C
  calc
    _ ≤ ∫ _t in (0:ℝ)..T, (2 / (n:ℝ)) := by
      apply intervalIntegral.integral_mono_on ht.le ((continuous_const.min hc.norm).intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
      intro t _; apply le_trans (min_le_right ..); rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; fin_cases i <;> simp [X,Real.norm_eq_abs] <;> apply div_le_div_of_nonneg_right _ hp.le
      · linarith [abs_sin_le_one ((n:ℝ)*t)]
      · rw [abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]; linarith [neg_one_le_cos ((n:ℝ)*t)]
    _ = _ := by simp; ring
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203109.main) := by
  intro H
  obtain ⟨x,u,h,hmin⟩ := H 2 2 (by decide) (by decide) T ht 0 0 U uc Prod.snd contDiff_snd C ⟨1, fun z => by unfold C; rw [abs_of_nonneg (le_min (by norm_num) (norm_nonneg _))]; exact min_le_left ..⟩ cc.lowerSemicontinuous ⟨_,_,wf 1 (by decide)⟩
  obtain ⟨_,hu,hac,_,_,hd⟩ := h
  have hx : ContinuousOn x (Icc 0 T) := by simpa [uIcc_of_le ht.le] using hac.continuousOn
  have hne : ∃ t ∈ Icc 0 T, x t ≠ 0 := by
    by_contra! hz
    have hi : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ Ioo 0 T := ae_restrict_mem measurableSet_Ioo
    have hpos : volume (Ioo 0 T) ≠ 0 := by rw [Real.volume_Ioo,sub_zero]; exact (ENNReal.ofReal_pos.mpr ht).ne'
    letI : (ae (volume.restrict (Ioo 0 T))).NeBot := ae_neBot.mpr (fun e => hpos (Measure.restrict_eq_zero.mp e))
    obtain ⟨t, hdt, hit⟩ := (hd.and hi).exists
    have he : x =ᶠ[𝓝 t] fun _ => 0 := Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 T, isOpen_Ioo.mem_nhds hit, fun s hs => hz s (Ioo_subset_Icc_self hs)⟩
    have h0 := hdt.unique ((hasDerivAt_const t (0 : V 2)).congr_of_eventuallyEq he)
    have hu' := (hu t (Ioo_subset_Icc_self hit)).1
    change u t = 0 at h0
    change (u t) 0 ^ 2 + (u t) 1 ^ 2 = 1 at hu'
    simp [h0] at hu'
  obtain ⟨t,hit,hn⟩ := hne
  have pos : 0 < cost T C x u := intervalIntegral.integral_pos ht (continuousOn_const.inf hx.norm) (fun s _ => le_min (by norm_num) (norm_nonneg _)) ⟨t,hit,lt_min (by norm_num) (norm_pos_iff.mpr hn)⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (T * 2 / cost T C x u)
  have hp : (0:ℝ) < n := lt_trans (by exact div_pos (mul_pos ht (by norm_num)) pos) hn
  have hn' : 0 < n := by exact_mod_cast hp
  have hh := (hmin _ _ (wf n hn')).trans (small n hn')
  rw [← mul_div_assoc, le_div_iff₀ hp] at hh
  have := (div_lt_iff₀ pos).mp hn
  nlinarith
