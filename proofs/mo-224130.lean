import OMAStatements.S_mo_224130
import Mathlib

/-!
# Proof of OMA.S_mo_224130.main

Proves that every atomless Borel probability measure `μ` on `ℝ` is isomorphic mod 0 to
Lebesgue measure `ν = volume.restrict (Set.Icc 0 1)`:

1. Define `cdf μ x := (μ (Set.Iic x)).toReal` and `quantile μ u := if u ∈ Set.Ioo 0 1 then
   sInf {x : ℝ | u ≤ cdf μ x} else 0`.
2. Establish monotonicity, `[0, 1]` bounds, limits `0` at `-∞` and `1` at `+∞`, and global
   continuity of `cdf μ` using continuity of measure and `μ {x} = 0` (`NullSingletonClass μ`).
3. Deduce `cdf μ (quantile μ u) = u` and the Galois connection `quantile μ u ≤ a ↔ u ≤ cdf μ a`
   for all `u ∈ Set.Ioo 0 1`, giving `Measurable (quantile μ)` and `(ν.map (quantile μ)) (Set.Iic a)
   = ENNReal.ofReal (cdf μ a) = μ (Set.Iic a)`, hence `ν.map (quantile μ) = μ`.
4. Conclude `μ.map (cdf μ) = ν.map (cdf μ ∘ quantile μ) = ν` from `cdf μ ∘ quantile μ =ᵐ[ν] id`,
   and show `quantile μ (cdf μ x) = x` `μ`-almost everywhere by covering `{x | quantile μ (cdf μ x) < x}`
   with `cdf μ ⁻¹' (Set.Ioo 0 1)ᶜ` and the countable union over `q : ℚ` of `{x | q < x ∧ cdf μ q = cdf μ x}`.
-/

namespace OMA.P_mo_224130

open Filter MeasureTheory Set OMA.S_mo_224130
open scoped Topology ENNReal

private noncomputable def cdf (μ : Measure ℝ) (x : ℝ) : ℝ :=
  (μ (Iic x)).toReal

private noncomputable def quantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then sInf {x : ℝ | u ≤ cdf μ x} else 0

private lemma cdf_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ cdf μ x :=
  ENNReal.toReal_nonneg

private lemma cdf_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) : cdf μ x ≤ 1 := by
  have hle : μ (Iic x) ≤ μ univ := measure_mono (subset_univ _)
  rw [measure_univ] at hle
  simpa [cdf] using ENNReal.toReal_mono ENNReal.one_ne_top hle

private lemma ofReal_cdf (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    ENNReal.ofReal (cdf μ x) = μ (Iic x) :=
  ENNReal.ofReal_toReal (measure_ne_top μ _)

private lemma cdf_mono (μ : Measure ℝ) [IsFiniteMeasure μ] : Monotone (cdf μ) := by
  intro x y hxy
  exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Iic_subset_Iic.mpr hxy))

private lemma tendsto_cdf_atBot (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (cdf μ) atBot (𝓝 0) := by
  have hanti : Antitone (fun n : ℕ => Iic (-(n : ℝ))) := fun m n hmn =>
    Iic_subset_Iic.mpr (neg_le_neg (Nat.cast_le.mpr hmn))
  have hinter : (⋂ n : ℕ, Iic (-(n : ℝ))) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    exact ⟨n, by linarith⟩
  have hm : Tendsto (fun n : ℕ => μ (Iic (-(n : ℝ)))) atTop (𝓝 0) := by
    have h0 := tendsto_measure_iInter_atTop (s := fun n : ℕ => Iic (-(n : ℝ)))
      (fun n => measurableSet_Iic.nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
    rw [hinter, measure_empty] at h0
    exact h0
  have hseq : Tendsto (fun n : ℕ => cdf μ (-(n : ℝ))) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal (by simp)).comp hm
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_atBot]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hseq) ε hε
  refine ⟨-(N : ℝ), fun x hx => ?_⟩
  have h1 : 0 ≤ cdf μ x := cdf_nonneg μ x
  have h2 : cdf μ x ≤ cdf μ (-(N : ℝ)) := cdf_mono μ hx
  have h3 : cdf μ (-(N : ℝ)) < ε := by
    have := hN N le_rfl
    simpa [Real.dist_eq, abs_of_nonneg (cdf_nonneg μ _)] using this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h1]
  linarith

private lemma tendsto_cdf_atTop (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (cdf μ) atTop (𝓝 1) := by
  have hmono : Monotone (fun n : ℕ => Iic (n : ℝ)) := fun m n hmn =>
    Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn)
  have hunion : (⋃ n : ℕ, Iic (n : ℝ)) = univ := by
    ext x
    simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    exact exists_nat_ge x
  have hm : Tendsto (fun n : ℕ => μ (Iic (n : ℝ))) atTop (𝓝 1) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hunion, measure_univ] at h1
    exact h1
  have hseq : Tendsto (fun n : ℕ => cdf μ (n : ℝ)) atTop (𝓝 1) :=
    (ENNReal.tendsto_toReal (by simp)).comp hm
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_atTop]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hseq) ε hε
  refine ⟨(N : ℝ), fun x hx => ?_⟩
  have h1 : cdf μ x ≤ 1 := cdf_le_one μ x
  have h2 : cdf μ (N : ℝ) ≤ cdf μ x := cdf_mono μ hx
  have h3 : 1 - ε < cdf μ (N : ℝ) := by
    have := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (cdf_le_one μ _))] at this
    linarith
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith

private lemma continuous_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hanti : Antitone (fun n : ℕ => Iic (x + 1 / ((n : ℝ) + 1))) := fun m n hmn =>
    Iic_subset_Iic.mpr (by gcongr)
  have hinter : (⋂ n : ℕ, Iic (x + 1 / ((n : ℝ) + 1))) = Iic x := by
    ext y
    simp only [mem_iInter, mem_Iic]
    refine ⟨fun hy => le_of_forall_pos_le_add fun ε hε => ?_, fun hy n => by
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact (hy n).trans (by linarith)
  have hmR : Tendsto (fun n : ℕ => μ (Iic (x + 1 / ((n : ℝ) + 1)))) atTop (𝓝 (μ (Iic x))) := by
    have h0 := tendsto_measure_iInter_atTop
      (s := fun n : ℕ => Iic (x + 1 / ((n : ℝ) + 1)))
      (fun n => measurableSet_Iic.nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
    rw [hinter] at h0
    exact h0
  have hseqR : Tendsto (fun n : ℕ => cdf μ (x + 1 / ((n : ℝ) + 1))) atTop (𝓝 (cdf μ x)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hmR
  have hmonoL : Monotone (fun n : ℕ => Iic (x - 1 / ((n : ℝ) + 1))) := fun m n hmn =>
    Iic_subset_Iic.mpr (by gcongr)
  have hunionL : (⋃ n : ℕ, Iic (x - 1 / ((n : ℝ) + 1))) = Iio x := by
    ext y
    simp only [mem_iUnion, mem_Iic, mem_Iio]
    refine ⟨fun ⟨n, hn⟩ => ?_, fun hy => ?_⟩
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
      exact ⟨n, by linarith⟩
  have hIio : μ (Iio x) = μ (Iic x) := by
    have hun : Iio x ∪ {x} = Iic x := by
      ext y
      simp only [mem_union, mem_Iio, mem_singleton_iff, mem_Iic]
      exact le_iff_lt_or_eq.symm
    refine le_antisymm (measure_mono Iio_subset_Iic_self) ?_
    calc
      μ (Iic x) = μ (Iio x ∪ {x}) := by rw [← hun]
      _ ≤ μ (Iio x) + μ {x} := measure_union_le _ _
      _ = μ (Iio x) := by simp [measure_singleton]
  have hmL : Tendsto (fun n : ℕ => μ (Iic (x - 1 / ((n : ℝ) + 1)))) atTop (𝓝 (μ (Iic x))) := by
    have h0 := tendsto_measure_iUnion_atTop (μ := μ) hmonoL
    rw [hunionL, hIio] at h0
    exact h0
  have hseqL : Tendsto (fun n : ℕ => cdf μ (x - 1 / ((n : ℝ) + 1))) atTop (𝓝 (cdf μ x)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hmL
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨n₁, hn₁⟩ := (Metric.tendsto_atTop.mp hseqL) ε hε
  obtain ⟨n₂, hn₂⟩ := (Metric.tendsto_atTop.mp hseqR) ε hε
  have hL : cdf μ x - cdf μ (x - 1 / ((n₁ : ℝ) + 1)) < ε := by
    have := hn₁ n₁ le_rfl
    have hle : cdf μ (x - 1 / ((n₁ : ℝ) + 1)) ≤ cdf μ x :=
      cdf_mono μ (sub_le_self x (by positivity))
    rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at this
  have hR : cdf μ (x + 1 / ((n₂ : ℝ) + 1)) - cdf μ x < ε := by
    have := hn₂ n₂ le_rfl
    have hle : cdf μ x ≤ cdf μ (x + 1 / ((n₂ : ℝ) + 1)) :=
      cdf_mono μ (le_add_of_nonneg_right (by positivity))
    rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at this
  refine ⟨min (1 / ((n₁ : ℝ) + 1)) (1 / ((n₂ : ℝ) + 1)), by positivity, fun {y} hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hy1 : x - 1 / ((n₁ : ℝ) + 1) ≤ y := by
    linarith [abs_lt.mp (lt_of_lt_of_le hy (min_le_left _ _))]
  have hy2 : y ≤ x + 1 / ((n₂ : ℝ) + 1) := by
    linarith [abs_lt.mp (lt_of_lt_of_le hy (min_le_right _ _))]
  have hc1 : cdf μ (x - 1 / ((n₁ : ℝ) + 1)) ≤ cdf μ y := cdf_mono μ hy1
  have hc2 : cdf μ y ≤ cdf μ (x + 1 / ((n₂ : ℝ) + 1)) := cdf_mono μ hy2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma quantile_set_nonempty (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : {x : ℝ | u ≤ cdf μ x}.Nonempty := by
  have hev : ∀ᶠ x in atTop, cdf μ x ∈ Ioi u :=
    (tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu.2)
  rw [eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  exact ⟨M, le_of_lt (mem_Ioi.mp (hM M le_rfl))⟩

private lemma quantile_set_bddBelow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : BddBelow {x : ℝ | u ≤ cdf μ x} := by
  have hev : ∀ᶠ x in atBot, cdf μ x ∈ Iio u :=
    (tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hu.1)
  rw [eventually_atBot] at hev
  obtain ⟨M, hM⟩ := hev
  refine ⟨M, fun x hx => ?_⟩
  by_contra hlt
  push Not at hlt
  have hfx : cdf μ x < u := hM x (le_of_lt hlt)
  exact (not_le_of_gt hfx) hx

private lemma cdf_quantile_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : cdf μ (quantile μ u) = u := by
  have hne := quantile_set_nonempty μ hu
  have hbd := quantile_set_bddBelow μ hu
  have hclosed : IsClosed {x : ℝ | u ≤ cdf μ x} := isClosed_le continuous_const (continuous_cdf μ)
  have hq_eq : quantile μ u = sInf {x : ℝ | u ≤ cdf μ x} := if_pos hu
  have hmem : quantile μ u ∈ {x : ℝ | u ≤ cdf μ x} := by
    rw [hq_eq]
    exact hclosed.csInf_mem hne hbd
  have hle : cdf μ (quantile μ u) ≤ u := by
    have hlt : ∀ n : ℕ, cdf μ (quantile μ u - 1 / ((n : ℝ) + 1)) < u := by
      intro n
      by_contra hge
      push Not at hge
      have h1 : quantile μ u ≤ quantile μ u - 1 / ((n : ℝ) + 1) := by
        rw [hq_eq] at hge ⊢
        exact csInf_le hbd hge
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have ht : Tendsto (fun n : ℕ => cdf μ (quantile μ u - 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (cdf μ (quantile μ u))) := by
      refine (continuous_cdf μ).continuousAt.tendsto.comp ?_
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub hinv
    exact le_of_tendsto ht (Eventually.of_forall fun n => le_of_lt (hlt n))
  exact le_antisymm hle hmem

private lemma quantile_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (a : ℝ) : quantile μ u ≤ a ↔ u ≤ cdf μ a := by
  constructor
  · intro hqa
    rw [← cdf_quantile_eq μ hu]
    exact cdf_mono μ hqa
  · intro hua
    rw [quantile, if_pos hu]
    exact csInf_le (quantile_set_bddBelow μ hu) hua

private lemma measurable_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Measurable (quantile μ) := by
  have hm : @Measurable ℝ ℝ Real.measurableSpace (MeasurableSpace.generateFrom (range Iic))
      (quantile μ) := by
    refine measurable_generateFrom ?_
    rintro _ ⟨a, rfl⟩
    have hpre : quantile μ ⁻¹' Iic a =
        (Ioo (0 : ℝ) 1 ∩ Iic (cdf μ a)) ∪ ((Ioo (0 : ℝ) 1)ᶜ ∩ { _u | (0 : ℝ) ≤ a }) := by
      ext u
      by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · simp only [mem_preimage, mem_Iic, quantile_le_iff μ hu a, mem_union, mem_inter_iff,
          mem_compl_iff, hu, true_and, false_and, not_true_eq_false, or_false]
      · rw [mem_preimage, mem_Iic, quantile, if_neg hu]
        simp [hu]
    rw [hpre]
    refine (measurableSet_Ioo.inter measurableSet_Iic).union (measurableSet_Ioo.compl.inter ?_)
    by_cases ha : (0 : ℝ) ≤ a <;> simp [ha]
  rwa [← borel_eq_generateFrom_Iic ℝ, ← BorelSpace.measurable_eq (α := ℝ)] at hm

private lemma volume_restrict_Ioo_compl :
    (volume.restrict (Icc (0 : ℝ) 1)) (Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [Measure.restrict_apply measurableSet_Ioo.compl]
  have hsub : (Ioo (0 : ℝ) 1)ᶜ ∩ Icc (0 : ℝ) 1 ⊆ ({0, 1} : Set ℝ) := by
    intro u ⟨hu1, hu2⟩
    simp only [mem_compl_iff, mem_Ioo, not_and, not_lt] at hu1
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases eq_or_lt_of_le hu2.1 with rfl | hpos
    · left; rfl
    · right; exact le_antisymm hu2.2 (hu1 hpos)
  refine measure_mono_null hsub ?_
  rw [show ({0, 1} : Set ℝ) = {0} ∪ {1} from rfl]
  exact measure_union_null (measure_singleton 0) (measure_singleton 1)

private theorem main_proof : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ],
    IsoModZero μ (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  intro μ _ _
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by simp [ν, Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc]⟩
  have hg_meas : Measurable (quantile μ) := measurable_quantile μ
  have hF_meas : Measurable (cdf μ) := (continuous_cdf μ).measurable
  have hpush_g : ν.map (quantile μ) = μ := by
    have : IsProbabilityMeasure (ν.map (quantile μ)) :=
      Measure.isProbabilityMeasure_map hg_meas.aemeasurable
    apply ext_of_generate_finite (range Iic)
    · exact BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact ⟨min a b, by ext x; simp⟩
    · rintro _ ⟨a, rfl⟩
      rw [Measure.map_apply hg_meas measurableSet_Iic]
      have hae : (quantile μ ⁻¹' Iic a : Set ℝ) =ᵐ[ν] Ioc 0 (cdf μ a) := by
        have hsub : {u : ℝ | (u ∈ quantile μ ⁻¹' Iic a) ≠ (u ∈ Ioc 0 (cdf μ a))} ⊆
            (Ioo (0 : ℝ) 1)ᶜ := by
          intro u hu hmem
          apply hu
          simp only [mem_preimage, mem_Iic, mem_Ioc, quantile_le_iff μ hmem a,
            show 0 < u from hmem.1, true_and]
        exact measure_mono_null hsub volume_restrict_Ioo_compl
      rw [measure_congr hae]
      have hsub_Icc : Ioc 0 (cdf μ a) ⊆ Icc (0 : ℝ) 1 := fun u ⟨hu1, hu2⟩ =>
        ⟨le_of_lt hu1, hu2.trans (cdf_le_one μ a)⟩
      rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left hsub_Icc,
        Real.volume_Ioc, sub_zero, ofReal_cdf]
    · simp [measure_univ]
  have hfg_ae : ∀ᵐ u ∂ν, cdf μ (quantile μ u) = u := by
    have hsub : {u : ℝ | cdf μ (quantile μ u) ≠ u} ⊆ (Ioo (0 : ℝ) 1)ᶜ := fun u hu hmem =>
      hu (cdf_quantile_eq μ hmem)
    exact measure_mono_null hsub volume_restrict_Ioo_compl
  have hpush_F : μ.map (cdf μ) = ν := by
    calc
      μ.map (cdf μ) = (ν.map (quantile μ)).map (cdf μ) := by rw [hpush_g]
      _ = ν.map (cdf μ ∘ quantile μ) := Measure.map_map hF_meas hg_meas
      _ = ν.map id := Measure.map_congr hfg_ae
      _ = ν := Measure.map_id
  have hgf_ae : ∀ᵐ x ∂μ, quantile μ (cdf μ x) = x := by
    let S : ℚ → Set ℝ := fun q => {x : ℝ | (q : ℝ) < x ∧ cdf μ q = cdf μ x}
    have hS_null : ∀ q : ℚ, μ (S q) = 0 := by
      intro q
      by_cases hbd : BddAbove (S q)
      · rcases (S q).eq_empty_or_nonempty with hemp | hne
        · simp [hemp]
        · let M : ℝ := sSup (S q)
          have hsub : S q ⊆ Ioc (q : ℝ) M := fun x hx =>
            ⟨hx.1, le_csSup hbd hx⟩
          have hqM : (q : ℝ) ≤ M := by
            obtain ⟨x, hx⟩ := hne
            exact le_trans (le_of_lt hx.1) (le_csSup hbd hx)
          have hM_eq : cdf μ M = cdf μ (q : ℝ) := by
            let T : Set ℝ := {y : ℝ | (q : ℝ) ≤ y ∧ cdf μ y = cdf μ (q : ℝ)}
            have hT_closed : IsClosed T :=
              (isClosed_le continuous_const continuous_id).inter
                (isClosed_eq (continuous_cdf μ) continuous_const)
            have hST : S q ⊆ T := fun x hx => ⟨le_of_lt hx.1, hx.2.symm⟩
            have hT_bd : BddAbove T := by
              rcases hbd with ⟨B, hB⟩
              refine ⟨max B (q : ℝ), fun y hy => ?_⟩
              rcases eq_or_lt_of_le hy.1 with rfl | hgt
              · exact le_max_right _ _
              · exact le_trans (hB ⟨hgt, hy.2.symm⟩) (le_max_left _ _)
            have hM_mem : M ∈ T := by
              have hMT : M = sSup T := by
                refine le_antisymm (csSup_le hne fun x hx => le_csSup hT_bd (hST hx)) ?_
                refine csSup_le (hne.mono hST) fun y hy => ?_
                rcases eq_or_lt_of_le hy.1 with rfl | hgt
                · exact hqM
                · exact le_csSup hbd ⟨hgt, hy.2.symm⟩
              rw [hMT]
              exact hT_closed.csSup_mem (hne.mono hST) hT_bd
            exact hM_mem.2
          have hIoc_null : μ (Ioc (q : ℝ) M) = 0 := by
            have hsdiff : Iic M \ Iic (q : ℝ) = Ioc (q : ℝ) M := by
              ext y
              simp
            rw [← hsdiff, measure_sdiff (Iic_subset_Iic.mpr hqM)
              measurableSet_Iic.nullMeasurableSet (measure_ne_top μ _),
              ← ofReal_cdf μ M, ← ofReal_cdf μ (q : ℝ), hM_eq, tsub_self]
          exact measure_mono_null hsub hIoc_null
      · have hconst : ∀ x : ℝ, (q : ℝ) ≤ x → cdf μ x = cdf μ (q : ℝ) := by
          intro x hx
          rw [not_bddAbove_iff] at hbd
          obtain ⟨y, hy, hxy⟩ := hbd x
          exact le_antisymm (hy.2 ▸ cdf_mono μ hxy.le) (cdf_mono μ hx)
        have hq_one : cdf μ (q : ℝ) = 1 := by
          have hlim : Tendsto (cdf μ) atTop (𝓝 (cdf μ (q : ℝ))) :=
            tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨(q : ℝ), fun x hx => (hconst x hx).symm⟩)
          exact tendsto_nhds_unique hlim (tendsto_cdf_atTop μ)
        have hcompl_null : μ (Iic (q : ℝ))ᶜ = 0 := by
          rw [measure_compl measurableSet_Iic (measure_ne_top μ _), measure_univ,
            ← ofReal_cdf μ (q : ℝ), hq_one, ENNReal.ofReal_one, tsub_self]
        refine measure_mono_null ?_ hcompl_null
        intro x hx
        simp only [mem_compl_iff, mem_Iic, not_le]
        exact hx.1
    have hF_bd_null : μ (cdf μ ⁻¹' (Ioo (0 : ℝ) 1)ᶜ) = 0 := by
      rw [← Measure.map_apply hF_meas measurableSet_Ioo.compl, hpush_F]
      exact volume_restrict_Ioo_compl
    have hsub : {x : ℝ | quantile μ (cdf μ x) ≠ x} ⊆
        (cdf μ ⁻¹' (Ioo (0 : ℝ) 1)ᶜ) ∪ ⋃ q : ℚ, S q := by
      intro x hx
      by_cases hmem : cdf μ x ∈ Ioo (0 : ℝ) 1
      · right
        have hle : quantile μ (cdf μ x) ≤ x := (quantile_le_iff μ hmem x).mpr le_rfl
        have hlt : quantile μ (cdf μ x) < x := lt_of_le_of_ne hle hx
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        refine mem_iUnion.mpr ⟨q, hq2, ?_⟩
        have h1 : cdf μ x ≤ cdf μ (q : ℝ) := by
          rw [← cdf_quantile_eq μ hmem]
          exact cdf_mono μ (le_of_lt hq1)
        have h2 : cdf μ (q : ℝ) ≤ cdf μ x := cdf_mono μ (le_of_lt hq2)
        exact le_antisymm h2 h1
      · left
        exact hmem
    exact measure_mono_null hsub (measure_union_null hF_bd_null (measure_iUnion_null hS_null))
  exact ⟨cdf μ, quantile μ, hF_meas, hg_meas, hpush_F, hpush_g, hgf_ae, hfg_ae⟩

end OMA.P_mo_224130

theorem OMA.solution : type_of% @OMA.S_mo_224130.main :=
  @OMA.P_mo_224130.main_proof
