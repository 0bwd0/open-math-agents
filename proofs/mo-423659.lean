import OMAStatements.S_mo_423659

open MeasureTheory Set Filter
open scoped ComplexInnerProductSpace FourierTransform SchwartzMap NNReal ENNReal

namespace OMA.X_mo_423659

open OMA.S_mo_423659

noncomputable abbrev H := lp (fun _ : ℤ => ℂ) 2
noncomputable abbrev D : Submodule ℂ H := ⊤

noncomputable def basisVector (n : ℤ) : H := lp.single 2 n 1

noncomputable def unitInput : D := ⟨basisVector 0, Submodule.mem_top⟩

noncomputable def bumpSpec : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def bump (t : ℝ) : ℂ := bumpSpec t

theorem bump_norm_le (t : ℝ) : ‖bump t‖ ≤ 1 := by
  change ‖(bumpSpec t : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg bumpSpec.nonneg]
  exact bumpSpec.le_one

theorem bump_zero_of_not_mem {t : ℝ} (h : t ∉ Ioo (0 : ℝ) 1) : bump t = 0 := by
  have hdist : bumpSpec.rOut ≤ dist t (1 / 2 : ℝ) := by
    change 1 / 2 ≤ dist t (1 / 2 : ℝ)
    rw [Real.dist_eq, le_abs]
    simp only [mem_Ioo, not_and_or, not_lt] at h
    rcases h with h | h
    · right
      linarith
    · left
      linarith
  simp [bump, bumpSpec.zero_of_le_dist hdist]

theorem bump_compact : HasCompactSupport bump :=
  bumpSpec.hasCompactSupport.comp_left Complex.ofReal_zero

theorem bump_smooth : ContDiff ℝ (⊤ : ℕ∞) bump :=
  Complex.ofRealCLM.contDiff.comp bumpSpec.contDiff

noncomputable def column (n : ℤ) : 𝓢(ℝ, ℂ) :=
  let e : ℝ ≃ₜ ℝ := Homeomorph.addRight (-(n : ℝ))
  (bump_compact.comp_homeomorph e).toSchwartzMap (bump_smooth.comp (by
    change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t + -(n : ℝ))
    exact contDiff_id.add contDiff_const))

theorem column_apply (n : ℤ) (t : ℝ) : column n t = bump (t - (n : ℝ)) := by
  simp [column, sub_eq_add_neg]

theorem column_zero_of_not_mem {n : ℤ} {t : ℝ}
    (h : t ∉ Ico (n : ℝ) ((n : ℝ) + 1)) : column n t = 0 := by
  rw [column_apply]
  apply bump_zero_of_not_mem
  intro ht
  exact h ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem column0_nonzero : column 0 ≠ 0 := by
  intro h
  have hh := congrArg (fun f : 𝓢(ℝ, ℂ) => f (1 / 2)) h
  have hb : bumpSpec (1 / 2) = 1 :=
    bumpSpec.one_of_mem_closedBall (Metric.mem_closedBall_self bumpSpec.rIn_pos.le)
  change column 0 (1 / 2) = (0 : ℂ) at hh
  rw [column_apply, Int.cast_zero, sub_zero, bump, hb, Complex.ofReal_one] at hh
  exact one_ne_zero hh

noncomputable def eval0 : D →ₗ[ℂ] ℂ where
  toFun u := u.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def operators (t : ℝ) : D →ₗ[ℂ] H :=
  eval0.smulRight (bump (t - (⌊t⌋ : ℝ)) • basisVector ⌊t⌋)

theorem pairing_explicit (u : D) (v : H) (t : ℝ) :
    ⟪v, operators t u⟫ = u.val 0 * (bump (t - (⌊t⌋ : ℝ)) * star (v ⌊t⌋)) := by
  change ⟪v, u.val 0 • (bump (t - (⌊t⌋ : ℝ)) • basisVector ⌊t⌋)⟫ = _
  rw [inner_smul_right, inner_smul_right, basisVector, lp.inner_single_right, RCLike.inner_apply]
  simp

theorem squared_norm_summable (v : H) : Summable (fun n => ‖v n‖ ^ 2) := by
  simpa [Real.rpow_two] using v.property.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

theorem step_memLp (v : H) : MemLp (fun t : ℝ => ‖v ⌊t⌋‖) 2 volume := by
  have hm : Measurable (fun t : ℝ => ‖v ⌊t⌋‖) :=
    (measurable_of_countable (fun n : ℤ => ‖v n‖)).comp Int.measurable_floor
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  let intervals := fun n : ℤ => Ico (n : ℝ) ((n : ℝ) + 1)
  have hcover : ⋃ n, intervals n = univ := by
    apply Set.eq_univ_of_forall
    intro t
    exact mem_iUnion.mpr ⟨⌊t⌋, Int.floor_le t, Int.lt_floor_add_one t⟩
  have hdisj : Pairwise (fun i j => Disjoint (intervals i) (intervals j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro t hi hj
    exact hij ((Int.floor_eq_on_Ico i t hi).symm.trans (Int.floor_eq_on_Ico j t hj))
  have hterm (n : ℤ) :
      (∫⁻ t in intervals n, ENNReal.ofReal (‖v ⌊t⌋‖ ^ 2)) = ENNReal.ofReal (‖v n‖ ^ 2) := by
    calc
      _ = ∫⁻ _ in intervals n, ENNReal.ofReal (‖v n‖ ^ 2) :=
        setLIntegral_congr_fun measurableSet_Ico fun t ht => by rw [Int.floor_eq_on_Ico n t ht]
      _ = _ := by simp [intervals, Real.volume_Ico]
  rw [hasFiniteIntegral_iff_enorm]
  calc
    (∫⁻ t : ℝ, ‖‖v ⌊t⌋‖ ^ 2‖ₑ) = ∫⁻ t in ⋃ n, intervals n, ENNReal.ofReal (‖v ⌊t⌋‖ ^ 2) := by
      rw [hcover, Measure.restrict_univ]
      apply lintegral_congr
      intro t
      exact Real.enorm_eq_ofReal (sq_nonneg (‖v ⌊t⌋‖))
    _ = ∑' n, ENNReal.ofReal (‖v n‖ ^ 2) := by
      rw [lintegral_iUnion (fun _ => measurableSet_Ico) hdisj]
      exact tsum_congr hterm
    _ < ∞ := (squared_norm_summable v).tsum_ofReal_lt_top

theorem operators_mem (u : D) (v : H) : MemLp (fun t => ⟪v, operators t u⟫) 2 volume := by
  have hfloor : Measurable (fun t : ℝ => (⌊t⌋ : ℝ)) :=
    (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp Int.measurable_floor
  have hm : Measurable (fun t => ⟪v, operators t u⟫) := by
    simp_rw [pairing_explicit]
    exact measurable_const.mul
      ((bump_smooth.continuous.measurable.comp (measurable_id.sub hfloor)).mul
        ((measurable_of_countable (fun n : ℤ => star (v n))).comp Int.measurable_floor))
  apply (step_memLp v).of_le_mul hm.aestronglyMeasurable (c := ‖u.val 0‖)
  filter_upwards with t
  simp only [pairing_explicit, norm_mul, norm_star, norm_norm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (bump_norm_le _)) (norm_nonneg _)

noncomputable def family : WeakL2 ℝ D :=
  ⟨operators, operators_mem⟩

theorem test_column (n : ℤ) (t : ℝ) : ⟪basisVector n, operators t unitInput⟫ = column n t := by
  classical
  by_cases ht : ⌊t⌋ = n
  · simp [pairing_explicit, unitInput, basisVector, column_apply, ht]
  · have hmem : t ∉ Ico (n : ℝ) ((n : ℝ) + 1) := fun hm => ht (Int.floor_eq_on_Ico n t hm)
    rw [column_zero_of_not_mem hmem, pairing_explicit]
    simp [unitInput, basisVector, Pi.single_eq_of_ne ht]

theorem transform_same_norm (n : ℤ) (k : ℝ) :
    ‖𝓕 (column n) k‖ = ‖𝓕 (column 0) k‖ := by
  have hEq (f : ℝ → ℂ) (w : ℝ) :
      𝓕 f w = Fourier.fourierIntegral Real.fourierChar volume f w := by
    rw [Real.fourier_real_eq]
    rfl
  simp only [SchwartzMap.fourier_coe, hEq]
  have hfun (i : ℤ) : (column i : ℝ → ℂ) = bump ∘ fun t => t + -(i : ℝ) := by
    funext t
    simpa only [Function.comp_apply, sub_eq_add_neg] using column_apply i t
  rw [hfun n, hfun 0, Fourier.fourierIntegral_comp_add_right,
    Fourier.fourierIntegral_comp_add_right]
  simp only [Circle.norm_smul]

end OMA.X_mo_423659

open OMA.S_mo_423659 OMA.X_mo_423659 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423659.main) := by
  intro h
  have hd : Dense (D : Set H) := by simp [D]
  obtain ⟨F, _, hF⟩ := h ℝ H D hd
  have hcolumns (n : ℤ) : (fun k => ((F family).val k unitInput) n) =ᵐ[volume]
      ((𝓕 (column n) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
    have hf := hF family unitInput (basisVector n)
    have hLp : pairing family unitInput (basisVector n) = (column n).toLp 2 volume := by
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall (test_column n)
    rw [hLp] at hf
    change (fun k => ⟪basisVector n, (F family).val k unitInput⟫) =ᵐ[volume]
      ((𝓕 ((column n).toLp 2 volume) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) at hf
    rw [SchwartzMap.toLp_fourier_eq] at hf
    simpa [basisVector, lp.inner_single_left, RCLike.inner_apply] using
      hf.trans ((𝓕 (column n)).coeFn_toLp 2 volume)
  have hall : ∀ᵐ k ∂(volume : Measure ℝ), ∀ n, ((F family).val k unitInput) n = 𝓕 (column n) k :=
    ae_all_iff.mpr hcolumns
  have hz : ((𝓕 (column 0) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [hall] with k hk
    by_contra hne
    have hs := squared_norm_summable ((F family).val k unitInput)
    simp_rw [hk, transform_same_norm] at hs
    have hfinite : Finite ℤ := Finite.of_summable_const (pow_pos (norm_pos_iff.mpr hne) _) hs
    exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℤ) hfinite
  have hz' := (Continuous.ae_eq_iff_eq (volume : Measure ℝ) (𝓕 (column 0)).continuous
    (continuous_const : Continuous (0 : ℝ → ℂ))).mp hz
  have hfzero : 𝓕 (column 0) = 0 := SchwartzMap.ext fun k => congrFun hz' k
  have hh : column 0 = 0 := (FourierTransform.fourierEquiv ℂ 𝓢(ℝ, ℂ)).injective (by
    rw [FourierTransform.fourierEquiv_apply, map_zero]
    exact hfzero)
  exact column0_nonzero hh
