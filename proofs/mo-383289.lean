import OMAStatements.S_mo_383289

namespace OMA.X_mo_383289

open MeasureTheory Set OMA.S_mo_383289
open scoped ENNReal RealInnerProductSpace

private theorem uniform_probability {E : Type} [MeasureSpace E] {s : Set E}
    (h₀ : volume s ≠ 0) (hfin : volume s ≠ ∞) : IsProbabilityMeasure (uniformVolume s) := by
  constructor
  simp [uniformVolume, Measure.smul_apply, ENNReal.inv_mul_cancel h₀ hfin]

private theorem uniform_apply {E : Type} [MeasureSpace E] {s t : Set E}
    (ht : MeasurableSet t) : uniformVolume s t = (volume s)⁻¹ * volume (t ∩ s) := by
  simp [uniformVolume, Measure.smul_apply, Measure.restrict_apply ht]

private noncomputable def pointLaw (d : ℕ) : Measure (Space d) :=
  uniformVolume (Metric.closedBall 0 1)

private theorem pointLaw_probability (d : ℕ) : IsProbabilityMeasure (pointLaw d) :=
  uniform_probability (Metric.measure_closedBall_pos volume _ zero_lt_one).ne' measure_closedBall_lt_top.ne

private noncomputable def offsetLaw : Measure ℝ := uniformVolume (Icc (-1) 1)

private theorem interval_volume : volume (Icc (-1 : ℝ) 1) = (2 : ℝ≥0∞) := by
  norm_num [Real.volume_Icc]

private theorem offsetLaw_probability : IsProbabilityMeasure offsetLaw :=
  uniform_probability (by rw [interval_volume]; norm_num) (by rw [interval_volume]; norm_num)

private theorem offset_tail {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    offsetLaw.real {b : ℝ | t < |b|} = 1 - t := by
  let := offsetLaw_probability
  have hset : {b : ℝ | t < |b|} = (Icc (-t) t)ᶜ := by
    ext b
    change t < |b| ↔ ¬ (-t ≤ b ∧ b ≤ t)
    rw [← abs_le, not_le]
  have hinter : Icc (-t) t ∩ Icc (-1) 1 = Icc (-t) t :=
    inter_eq_left.mpr (Icc_subset_Icc (by linarith) ht₁)
  rw [hset, probReal_compl_eq_one_sub measurableSet_Icc]
  congr 1
  rw [offsetLaw, measureReal_def, uniform_apply measurableSet_Icc, hinter, interval_volume,
    ENNReal.toReal_mul, ENNReal.toReal_inv, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  norm_num
  ring

private theorem ball_scale (d : ℕ) (x : Space d) (r : ℝ) :
    volume (Metric.closedBall x r) = ENNReal.ofReal r ^ (d + 1) *
      volume (Metric.closedBall (0 : Space d) 1) := by
  rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall (Fin (d + 1)) 0 1]
  simp

private theorem cap_in_ball {d : ℕ} {a : ℝ} {x : Space d}
    (hx : x ∈ Metric.closedBall (0 : Space d) 1) (ha : a ^ 2 ≤ a * x 0) :
    x ∈ Metric.closedBall (EuclideanSpace.single 0 a) (Real.sqrt (1 - a ^ 2)) := by
  have hnorm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  have hnormsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hinner : ⟪x, EuclideanSpace.single 0 a⟫ = a * x 0 := by
    simp [EuclideanSpace.inner_single_right]
  have hsingle : ‖EuclideanSpace.single (𝕜 := ℝ) (0 : Fin (d + 1)) a‖ ^ 2 = a ^ 2 := by
    simp [EuclideanSpace.single, PiLp.norm_single, sq_abs]
  rw [norm_sub_sq_real, hinner, hsingle]
  by_cases h : 0 ≤ 1 - a ^ 2
  · rw [Real.sq_sqrt h]
    linarith
  · nlinarith [sq_nonneg (Real.sqrt (1 - a ^ 2))]

private theorem point_tail (d : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    (pointLaw d).real {x | t < |x 0|} ≤ 2 * (Real.sqrt (1 - t ^ 2)) ^ (d + 1) := by
  let r := Real.sqrt (1 - t ^ 2)
  have hr : 0 < r := Real.sqrt_pos_of_pos (by nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr ht₁.le)])
  let ball := Metric.closedBall (0 : Space d) 1
  have hball₀ : volume ball ≠ 0 := (Metric.measure_closedBall_pos volume _ zero_lt_one).ne'
  have hballfin : volume ball ≠ ∞ := measure_closedBall_lt_top.ne
  have hmeas : MeasurableSet {x : Space d | t < |x 0|} := by
    exact measurableSet_lt measurable_const ((EuclideanSpace.proj (0 : Fin (d + 1))).continuous.measurable.abs)
  have hincl : {x : Space d | t < |x 0|} ∩ ball ⊆
      Metric.closedBall (EuclideanSpace.single 0 t) r ∪
        Metric.closedBall (EuclideanSpace.single 0 (-t)) r := by
    rintro x ⟨hx, hunit⟩
    change t < |x 0| at hx
    rcases lt_abs.mp hx with h | h
    · exact Or.inl (cap_in_ball hunit (by nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr h.le)]))
    · exact Or.inr (by
        have hc := cap_in_ball (a := -t) hunit (by nlinarith [mul_nonneg ht₀ (show 0 ≤ -x 0 - t by linarith)])
        simpa [r] using hc)
  have hvol := (measure_mono (μ := volume) hincl).trans (measure_union_le _ _)
  rw [ball_scale d _ r, ball_scale d _ r, ← add_mul] at hvol
  have huniform : pointLaw d {x | t < |x 0|} ≤ ENNReal.ofReal r ^ (d + 1) + ENNReal.ofReal r ^ (d + 1) := by
    unfold pointLaw
    rw [uniform_apply hmeas]
    calc
      _ ≤ (volume ball)⁻¹ * ((ENNReal.ofReal r ^ (d + 1) + ENNReal.ofReal r ^ (d + 1)) * volume ball) :=
        mul_le_mul_right hvol _
      _ = _ := by rw [mul_comm _ (volume ball), ENNReal.inv_mul_cancel_left hball₀ hballfin]
  have hreal := ENNReal.toReal_mono (by finiteness) huniform
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le] at hreal
  simpa only [measureReal_def, r, two_mul] using hreal

private theorem sample_good (d n : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    1 - (n : ℝ) * (2 * (Real.sqrt (1 - t ^ 2)) ^ (d + 1)) ≤
      (Measure.pi fun _ : Fin n => pointLaw d).real {x | ∀ i, |x i 0| ≤ t} := by
  let : IsProbabilityMeasure (pointLaw d) := pointLaw_probability d
  let μ := Measure.pi fun _ : Fin n => pointLaw d
  let bad : Set (Space d) := {x | t < |x 0|}
  have hmeas : MeasurableSet bad := by
    exact measurableSet_lt measurable_const ((EuclideanSpace.proj (0 : Fin (d + 1))).continuous.measurable.abs)
  let badAt (i : Fin n) : Set (Fin n → Space d) := (fun x => x i) ⁻¹' bad
  have heq : {x : Fin n → Space d | ∀ i, |x i 0| ≤ t} = (⋃ i, badAt i)ᶜ := by
    ext x
    simp [badAt, bad, not_lt]
  change _ ≤ μ.real _
  rw [heq, probReal_compl_eq_one_sub (MeasurableSet.iUnion fun i => (measurable_pi_apply i) hmeas)]
  have hmarginal (i : Fin n) : μ.real (badAt i) = (pointLaw d).real bad := by
    exact congrArg ENNReal.toReal
      ((measurePreserving_eval (fun _ : Fin n => pointLaw d) i).measure_preimage hmeas.nullMeasurableSet)
  have hsum := measureReal_iUnion_fintype_le (μ := μ) badAt
  simp_rw [hmarginal] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have htail := mul_le_mul_of_nonneg_left (point_tail d ht₀ ht₁) (Nat.cast_nonneg n)
  linarith

private theorem good_outside_failure (d n : ℕ) (t : ℝ) :
    {x : Fin n → Space d | ∀ i, |x i 0| ≤ t} ×ˢ {b : ℝ | t < |b|} ⊆ failure d n := by
  rintro ⟨x, b⟩ ⟨hx, hb⟩ ⟨z, hz, hcoord⟩
  have hconv : Convex ℝ ((EuclideanSpace.projₗ (0 : Fin (d + 1))) ⁻¹' Icc (-t) t) :=
    (convex_Icc _ _).linear_preimage _
  have hsub : range x ⊆ (EuclideanSpace.projₗ (0 : Fin (d + 1))) ⁻¹' Icc (-t) t := by
    rintro _ ⟨i, rfl⟩
    exact abs_le.mp (hx i)
  have hbound := convexHull_min hsub hconv hz
  change -t ≤ z 0 ∧ z 0 ≤ t at hbound
  rw [hcoord] at hbound
  exact (not_lt_of_ge (abs_le.mpr hbound)) hb

end OMA.X_mo_383289

open MeasureTheory Set OMA.S_mo_383289 OMA.X_mo_383289 in
theorem OMA.solution : type_of% @OMA.S_mo_383289.main := by
  intro d n _ p hp₀ hp₁ hp
  let t := (1 - p) / (1 + p)
  have hden : 0 < 1 + p := by linarith
  have ht₀ : 0 ≤ t := div_nonneg (by linarith) hden.le
  have ht₁ : t < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  let r := Real.sqrt (1 - t ^ 2)
  let : IsProbabilityMeasure (pointLaw d) := pointLaw_probability d
  let := offsetLaw_probability
  have hfail : (1 - (n : ℝ) * (2 * r ^ (d + 1))) * (1 - t) ≤ p := calc
    _ ≤ (Measure.pi fun _ : Fin n => pointLaw d).real {x | ∀ i, |x i 0| ≤ t} * (1 - t) :=
      mul_le_mul_of_nonneg_right (sample_good d n ht₀ ht₁) (by linarith)
    _ = (trial d n).real ({x | ∀ i, |x i 0| ≤ t} ×ˢ {b | t < |b|}) := by
      change _ = ((Measure.pi fun _ : Fin n => pointLaw d).prod offsetLaw).real _
      rw [measureReal_prod_prod, offset_tail ht₀ ht₁.le]
    _ ≤ (trial d n).real (failure d n) := by
      change _ ≤ ((Measure.pi fun _ : Fin n => pointLaw d).prod offsetLaw).real _
      refine measureReal_mono (good_outside_failure d n t) ?_
      change ((Measure.pi fun _ : Fin n => pointLaw d).prod offsetLaw) (failure d n) ≠ ⊤
      exact (measure_lt_top _ _).ne
    _ ≤ p := hp
  have htformula : 1 - t = 2 * p / (1 + p) := by
    dsimp [t]
    field_simp
    ring
  rw [htformula, ← mul_div_assoc, div_le_iff₀ hden] at hfail
  have hcancel : (1 - (n : ℝ) * (2 * r ^ (d + 1))) * 2 ≤ 1 + p := by
    apply le_of_mul_le_mul_right _ hp₀
    convert hfail using 1 <;> ring
  have hsqrt : 0 < Real.sqrt p := Real.sqrt_pos_of_pos hp₀
  have hrformula : r = 2 * Real.sqrt p / (1 + p) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    dsimp [r, t]
    rw [Real.sq_sqrt (by nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr ht₁.le)])]
    field_simp
    nlinarith [Real.sq_sqrt hp₀.le]
  have hrpos : 0 < r := by
    rw [hrformula]
    positivity
  have hinv : (1 + p) / (2 * Real.sqrt p) = r⁻¹ := by rw [hrformula, inv_div]
  rw [hinv, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hrpos _)]
  linarith
