import OMAStatements.S_mo_186602

/-
Crux. For every isometry f : ℝ → Space 2 and all a, b, t : ℝ with a < t < b,
upperSphericalDensity 1 (f '' Set.Icc a b) (f t) = 1.
Indeed, for every 0 < r < min (t - a) (b - t), the intersection with the closed
ball is f '' Set.Icc (t - r) (t + r), of Hausdorff measure 2 * r.
-/

open OMA.S_mo_186602 MeasureTheory Set Filter Metric
open scoped Topology

private theorem densityLine {f : ℝ → Space 2} (hf : Isometry f) {a b t : ℝ}
    (ha : a < t) (hb : t < b) :
    upperSphericalDensity 1 (f '' Icc a b) (f t) = 1 := by
  have hδ : 0 < min (t - a) (b - t) := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  unfold upperSphericalDensity
  refine (Filter.limsup_congr (v := fun _ => 1) ?_).trans (Filter.limsup_const 1)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hsub : closedBall t r ⊆ Icc a b := by
    rw [Real.closedBall_eq_Icc]
    intro y hy
    have hra := (lt_min_iff.mp hr.2).1
    have hrb := (lt_min_iff.mp hr.2).2
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have heq : f '' Icc a b ∩ closedBall (f t) r = f '' closedBall t r := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hball⟩
      exact ⟨z, by simpa only [mem_closedBall, hf.dist_eq] using hball, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hsub hz, rfl⟩, by simpa only [mem_closedBall, hf.dist_eq] using hz⟩
  rw [heq, hf.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real,
    Real.closedBall_eq_Icc, Real.volume_Icc, ENNReal.rpow_one,
    show t + r - (t - r) = 2 * r by ring]
  exact ENNReal.div_self (by simp [hr.1]) ENNReal.ofReal_ne_top

private theorem densityOutside {E : Set (Space 2)} (hE : IsClosed E) {x : Space 2}
    (hx : x ∉ E) : upperSphericalDensity 1 E x = 0 := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hE.isOpen_compl.mem_nhds hx)
  unfold upperSphericalDensity
  refine (Filter.limsup_congr (v := fun _ => 0) ?_).trans (Filter.limsup_const 0)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have he : E ∩ closedBall x r = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr (fun y hy => ?_)
    exact (hsub (Metric.closedBall_subset_ball hr.2 hy.2)) hy.1
  simp [he]

private theorem expConjugateDet (L : ℂ ≃L[ℝ] Space 2) (x : Space 2) :
    (fderiv ℝ (fun y => L (Complex.exp (L.symm y))) x).toLinearMap.det ≠ 0 := by
  have h₁ := (Complex.hasStrictFDerivAt_exp_real (L.symm x)).hasFDerivAt.comp x
    L.symm.hasFDerivAt
  have h₂ := L.hasFDerivAt.comp x h₁
  change HasFDerivAt (fun y => L (Complex.exp (L.symm y))) _ x at h₂
  rw [h₂.fderiv]
  intro hdet
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet
  rw [LinearMap.ker_eq_bot]
  intro y z hyz
  change L (Complex.exp (L.symm x) * L.symm y) =
    L (Complex.exp (L.symm x) * L.symm z) at hyz
  exact L.symm.injective (mul_left_cancel₀ (Complex.exp_ne_zero _) (L.injective hyz))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186602.main) := by
  intro h
  let e := Complex.orthonormalBasisOneI.repr
  let L := e.toContinuousLinearEquiv
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let f : ℝ → Space 2 := fun t => e (t : ℂ)
  let g : ℝ → Space 2 := fun t => e ((t : ℂ) + c)
  let E := f '' Icc 0 1
  let S := g '' Ioo 0 1
  let φ : Space 2 → Space 2 := fun x => L (Complex.exp (L.symm x))
  have hf : Isometry f := e.isometry.comp Complex.isometry_ofReal
  have hShiftIso : Isometry g := by
    refine e.isometry.comp (Isometry.of_dist_eq (fun x y => ?_))
    rw [dist_add_right, Complex.isometry_ofReal.dist_eq]
  have hE : IsClosed E := (isCompact_Icc.image hf.continuous).isClosed
  have hE₁ : Measure.hausdorffMeasure 1 E = 1 := by
    change Measure.hausdorffMeasure 1 (f '' Icc 0 1) = 1
    rw [hf.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real, Real.volume_Icc]
    simp
  have hS₁ : Measure.hausdorffMeasure 1 S = 1 := by
    change Measure.hausdorffMeasure 1 (g '' Ioo 0 1) = 1
    rw [hShiftIso.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real, Real.volume_Ioo]
    simp
  have hφ : ContDiff ℝ 1 φ :=
    L.contDiff.comp (Complex.contDiff_exp.comp L.symm.contDiff)
  have hEa : φ '' E = f '' Icc 1 (Real.exp 1) := by
    calc
      φ '' E = f '' (Real.exp '' Icc 0 1) := by
        change φ '' (f '' Icc 0 1) = _
        rw [Set.image_image, Set.image_image]
        apply congrArg (fun k : ℝ → Space 2 => k '' Icc 0 1)
        funext t
        change L (Complex.exp (L.symm (L (t : ℂ)))) = L (Real.exp t : ℂ)
        rw [L.symm_apply_apply, Complex.ofReal_exp]
      _ = _ := by rw [Real.image_exp_Icc, Real.exp_zero]
  have hshift (t : ℝ) : φ (g t) = f (Real.exp t) := by
    change L (Complex.exp (L.symm (L ((t : ℂ) + c)))) = L (Real.exp t : ℂ)
    rw [L.symm_apply_apply, Complex.ofReal_exp, Complex.exp_periodic t]
  have hnotin (t : ℝ) : g t ∉ E := by
    rintro ⟨v, _, hv⟩
    have hi := congrArg Complex.im (e.injective hv)
    simp [c, Complex.mul_im] at hi
  have hbad : S ⊆ {x | ¬ upperSphericalDensity 1 E x =
      upperSphericalDensity 1 (φ '' E) (φ x)} := by
    rintro _ ⟨t, ht, rfl⟩
    have hlow : 1 < Real.exp t := by
      simpa using Real.exp_strictMono ht.1
    have hhigh : Real.exp t < Real.exp 1 := Real.exp_strictMono ht.2
    rw [Set.mem_ofPred_eq, densityOutside hE (hnotin t), hEa, hshift, densityLine hf hlow hhigh]
    exact zero_ne_one
  have hae := h 2 1 zero_lt_one (by norm_num) E hE.measurableSet.nullMeasurableSet
    (by rw [hE₁]; exact zero_lt_one) (by rw [hE₁]; exact ENNReal.one_lt_top)
    φ hφ (expConjugateDet L)
  have hn := measure_mono_null hbad (ae_iff.mp hae)
  exact one_ne_zero (hS₁.symm.trans hn)
