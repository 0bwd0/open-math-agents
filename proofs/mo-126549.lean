import OMAStatements.S_mo_126549

open MeasureTheory Filter Set
open scoped Topology

namespace OMA.X_mo_126549

lemma intervalLaw (u v : ℝ) (huv : u < v) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ ≪ volume ∧ ∀ᵐ x ∂μ, x ∈ Icc u v := by
  let f : ContDiffBump ((u + v) / 2) :=
    ⟨(v - u) / 4, (v - u) / 2, by linarith, by linarith⟩
  let g := fun x => ENNReal.ofReal (f.normed volume x)
  refine ⟨volume.withDensity g, ⟨?_⟩, withDensity_absolutelyContinuous _ _, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    change (∫⁻ x, ENNReal.ofReal (f.normed volume x)) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal f.integrable_normed
      (ae_of_all _ fun x => f.nonneg_normed x), f.integral_normed, ENNReal.ofReal_one]
  · have hg : Measurable g := ENNReal.measurable_ofReal.comp f.continuous_normed.measurable
    apply (ae_withDensity_iff hg).2
    refine ae_of_all _ fun x hx => ?_
    have hmem : x ∈ Function.support (f.normed volume) := by
      intro he
      exact hx (by simp [g, he])
    rw [f.support_normed_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
    change -((v - u) / 2) < x - (u + v) / 2 ∧ x - (u + v) / 2 < (v - u) / 2 at hmem
    constructor <;> linarith [hmem.1, hmem.2]

end OMA.X_mo_126549

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126549.main) := by
  intro hall
  obtain ⟨μ, hμ, hμac, hX⟩ := OMA.X_mo_126549.intervalLaw 1 (3 / 2) (by norm_num)
  let : IsProbabilityMeasure μ := hμ
  obtain ⟨B, hlim, hbound⟩ := hall μ hμac (hX.mono fun x hx => by linarith [hx.1]) 2 4
    (by norm_num) (by norm_num)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), B ε < 1 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have heps : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hεpos, hεlt, hlt, hb⟩ :=
    (hpos.and (heps.and (hsmall.and hbound))).exists
  have hε : 0 < ε := hεpos
  obtain ⟨ν, hν, hνac, hY⟩ :=
    OMA.X_mo_126549.intervalLaw 2 (2 * (1 + ε)) (by linarith)
  let : IsProbabilityMeasure ν := hν
  have hdom : ∀ᵐ p ∂μ.prod ν, p.1 ≤ p.2 ∧ p.2 ≤ 4 * p.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hX, Measure.quasiMeasurePreserving_snd.ae hY]
      with p hp hq
    constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
  have h := hb (μ.prod ν) (by simp) (by simpa using hνac) hdom
  have hone : ν (Icc 2 (2 * (1 + ε))) = 1 := (mem_ae_iff_prob_eq_one measurableSet_Icc).1 hY
  simp [hone, not_le.mpr hlt] at h
