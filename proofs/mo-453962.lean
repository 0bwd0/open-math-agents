import OMAStatements.S_mo_453962

noncomputable section

namespace OMA.SlowDiagonal

open Set Filter MeasureTheory OMA.S_mo_453962
open scoped Topology MatrixGroups

instance : BorelSpace X := ⟨rfl⟩

instance : LocallyCompactSpace G := by
  letI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

instance : SecondCountableTopology G := by
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology

theorem diag_one (a : ℝ) : diag a 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag,Matrix.one_apply]

theorem diag_mul (a : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    diag a (s*t) = diag a s * diag a t := by
  apply Subtype.ext
  change (diag a (s*t)).val = (diag a s).val * (diag a t).val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag,Matrix.mul_apply,Fin.sum_univ_two, Real.log_mul hs.ne' ht.ne',mul_add,Real.exp_add,mul_comm]

theorem continuous_diag (a : ℝ) {t : ℝ} (ht : 0 < t) : ContinuousAt (diag a) t := by
  apply tendsto_subtype_rng.mpr
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [diag] <;> fun_prop (disch := positivity)

theorem two_points : ∃ x y : X, x ≠ y := by
  let b : G := ⟨!![1,(1/2:ℝ); 0,1], by norm_num [Matrix.det_fin_two]⟩
  refine ⟨QuotientGroup.mk (1:G),QuotientGroup.mk b,?_⟩
  intro he
  have hb : b ∈ Gamma := by simpa using QuotientGroup.eq.mp he
  obtain ⟨z,hz⟩ := hb
  have hc := congrArg (fun g : G => g 0 1) hz
  change (z 0 1 : ℝ) = 1/2 at hc
  have h2 : (2 : ℝ) * (z 0 1 : ℝ) = 1 := by linarith
  have : 2*z 0 1 = (1 : ℤ) := by exact_mod_cast h2
  omega

theorem positive_opens (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ) : μ.IsOpenPosMeasure := by
  obtain ⟨y,hy⟩ := Measure.nonempty_support (NeZero.ne μ)
  refine ⟨fun U hU ⟨x,hx⟩ => ?_⟩
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G y x
  have hh : (fun z : X => g • z) ⁻¹' U ∈ 𝓝 y :=
    (continuous_const_smul g).continuousAt (hU.mem_nhds (hg.symm ▸ hx))
  have hp := (Measure.mem_support_iff_forall y).mp hy _ hh
  rw [(hμ g).measure_preimage hU.measurableSet.nullMeasurableSet] at hp
  exact hp.ne'

theorem bump (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ f : C(X,ℝ), HasCompactSupport f ∧ EqOn f 0 Uᶜ ∧ 0 < ∫ y, f y ∂μ := by
  obtain ⟨f,hx',hz,hc,hn⟩ := exists_continuous_one_zero_of_isCompact
    (s := {x}) isCompact_singleton hU.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr (singleton_subset_iff.mpr hx))
  refine ⟨f,hc,hz,integral_pos_of_integrable_nonneg_nonzero (x := x) f.continuous
    (f.continuous.integrable_of_hasCompactSupport hc) (fun y => (hn y).1) ?_⟩
  have hp : f x = 1 := hx' (mem_singleton x)
  exact hp.trans_ne one_ne_zero

theorem shortPos {F : ℝ → ℝ} (hF : ContinuousOn F (Ioi 0)) {m c : ℝ} (hm : 0 < m)
    (hc : 1 < c) (h : Tendsto (fun T : ℝ => (∫ t in (1:ℝ)..T, F t)/T) atTop (𝓝 m)) :
    ∀ᶠ T : ℝ in atTop, 0 < ∫ t in T..c*T, F t := by
  have hC : 0 < c := lt_trans zero_lt_one hc
  have hl := ((h.comp (tendsto_id.const_mul_atTop hC)).const_mul c).sub h
  have he := hl.eventually (Ioi_mem_nhds (show 0 < c*m-m by nlinarith [mul_pos (sub_pos.mpr hc) hm]))
  filter_upwards [he,eventually_gt_atTop (1:ℝ)] with T hT hT1
  change 0 < c*((∫ t in (1:ℝ)..c*T,F t)/(c*T)) - (∫ t in (1:ℝ)..T,F t)/T at hT
  have ht : 0 < T := lt_trans zero_lt_one hT1
  have ht' : T ≤ c*T := by nlinarith [mul_pos (sub_pos.mpr hc) ht]
  have i1 : IntervalIntegrable F volume 1 T := ContinuousOn.intervalIntegrable_of_Icc hT1.le
    (hF.mono (fun z h => lt_of_lt_of_le zero_lt_one h.1))
  have i2 : IntervalIntegrable F volume T (c*T) := ContinuousOn.intervalIntegrable_of_Icc ht'
    (hF.mono (fun z h => lt_of_lt_of_le ht h.1))
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2] at hT
  field_simp [hC,ht] at hT
  nlinarith

theorem noPoint (a : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] (x : X) :
    ¬ Equidistributes a μ x := by
  intro h
  obtain ⟨x₀,x₁,hne⟩ := two_points
  obtain ⟨U,V,hU,hV,h₀,h₁,hd⟩ := t2_separation hne
  obtain ⟨f,hfc,hfz,hfm⟩ := bump μ hV h₁
  have ha : ContinuousAt (fun p : ℝ × X => diag a p.1 • p.2) (1,x₀) :=
    ((continuous_diag a zero_lt_one).comp (f := Prod.fst) (x := ((1:ℝ),x₀)) continuousAt_fst).smul continuousAt_snd
  have hh : (fun p : ℝ × X => diag a p.1 • p.2) ⁻¹' U ∈ 𝓝 (1,x₀) :=
    ha (by simpa [diag_one] using hU.mem_nhds h₀)
  obtain ⟨I,W,hI,hi,hW,hw,hiw⟩ := mem_nhds_prod_iff'.mp hh
  obtain ⟨c,hc,hcI⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds (hI.mem_nhds hi))
  obtain ⟨g,hgc,hgz,hgm⟩ := bump μ hW hw
  have window (b : C(X,ℝ)) (hb : HasCompactSupport b) (hm : 0 < ∫ y, b y ∂μ) :=
    shortPos (c := c) (F := fun t => b (diag a t • x))
      (fun t ht => (b.continuous.continuousAt.comp ((continuous_diag a ht).smul continuousAt_const)).continuousWithinAt)
      hm hc (h b hb)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (window f hfc hfm)
  have vanish (T : ℝ) (hT : R ≤ T) (hp : 0 < T) : g (diag a T • x) = 0 := by
    apply hgz
    intro hW'
    have hc' : T ≤ c*T := by nlinarith [mul_pos (sub_pos.mpr hc) hp]
    apply (hR T hT).ne'
    apply intervalIntegral.integral_zero_ae
    filter_upwards with t ht
    rw [uIoc_of_le hc'] at ht
    have hi' : t/T ∈ Icc 1 c := ⟨(le_div_iff₀ hp).mpr (by simpa using ht.1.le),
      (div_le_iff₀ hp).mpr ht.2⟩
    have he := hiw (show (t/T,diag a T • x) ∈ I ×ˢ W from ⟨hcI hi',hW'⟩)
    have htu : 0 < t/T := lt_of_lt_of_le zero_lt_one hi'.1
    change diag a (t/T) • (diag a T • x) ∈ U at he
    rw [← mul_smul,← diag_mul a htu hp,div_mul_cancel₀ t hp.ne'] at he
    exact hfz (fun hv => Set.disjoint_left.mp hd he hv)
  obtain ⟨T,hT,hR',hp⟩ := ((window g hgc hgm).and
    ((eventually_ge_atTop R).and (eventually_gt_atTop (0:ℝ)))).exists
  apply hT.ne'
  apply intervalIntegral.integral_zero_ae
  filter_upwards with t ht
  rw [uIoc_of_le (show T ≤ c*T by nlinarith [mul_pos (sub_pos.mpr hc) hp])] at ht
  exact vanish t (hR'.trans ht.1.le) (hp.trans ht.1)

end OMA.SlowDiagonal

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453962.main) := by
  rintro ⟨μ,hp,hinv,h⟩
  letI := hp
  letI := OMA.SlowDiagonal.positive_opens μ hinv
  obtain ⟨x,hx⟩ := (h 1 zero_lt_one).exists
  exact OMA.SlowDiagonal.noPoint 1 μ x hx
