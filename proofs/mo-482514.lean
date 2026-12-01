import OMAStatements.S_mo_482514

namespace OMA.X_mo_482514

open MeasureTheory Set Filter OMA.S_mo_482514

universe u
variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}

private theorem past_le (hX : ∀ t, Measurable (X t)) (t : ℕ) : past X t ≤ mΩ :=
  iSup_le fun i => (hX i).comap_le

omit mΩ in
private theorem past_mono {j t : ℕ} (h : j ≤ t) : past X j ≤ past X t := by
  unfold past
  exact iSup_le fun i => le_iSup_of_le (⟨i, i.isLt.trans_le h⟩ : Fin t) le_rfl

omit mΩ in
private theorem measurable_X_past {j t : ℕ} (h : j < t) : Measurable[past X t] (X j) := by
  apply Measurable.of_comap_le
  exact le_iSup_of_le (⟨j, h⟩ : Fin t) le_rfl

omit [IsProbabilityMeasure μ] in
private theorem measurable_prediction (j : ℕ) : Measurable[past X j] (prediction μ X j) := by
  unfold prediction
  exact measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)

omit [IsProbabilityMeasure μ] in
private theorem prediction_bounds (j : ℕ) (ω : Ω) :
    0 ≤ prediction μ X j ω ∧ prediction μ X j ω ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem integrable_X (hX : ∀ t, Measurable (X t))
    (hBool : ∀ t ω, X t ω = 0 ∨ X t ω = 1) (t : ℕ) : Integrable (X t) μ := by
  refine Integrable.of_bound (hX t).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rcases hBool t ω with h | h <;> simp [h]

private theorem prediction_ae (hX : ∀ t, Measurable (X t))
    (hBool : ∀ t ω, X t ω = 0 ∨ X t ω = 1) (t : ℕ) :
    prediction μ X t =ᵐ[μ] μ[X t | past X t] := by
  have h₀ : 0 ≤ᵐ[μ] μ[X t | past X t] := condExp_nonneg (ae_of_all _ fun ω => by
    change 0 ≤ X t ω
    rcases hBool t ω with h | h <;> simp [h])
  have h₁ : μ[X t | past X t] ≤ᵐ[μ] μ[(fun _ => (1 : ℝ)) | past X t] :=
    condExp_mono (integrable_X (μ := μ) hX hBool t) (integrable_const _) (ae_of_all _ fun ω => by
      change X t ω ≤ 1
      rcases hBool t ω with h | h <;> simp [h])
  rw [condExp_const (past_le hX t) 1] at h₁
  filter_upwards [h₀, h₁] with ω hnonneg hle
  change 0 ≤ (μ[X t | past X t]) ω at hnonneg
  change (μ[X t | past X t]) ω ≤ 1 at hle
  simp [prediction, min_eq_right hle, max_eq_right hnonneg]

private noncomputable def normalizer (θ p : ℝ) : ℝ := 1 + (Real.exp θ - 1) * p

omit mΩ in
private theorem normalizer_measurable {m : MeasurableSpace Ω} {p : Ω → ℝ}
    (hp : Measurable[m] p) (θ : ℝ) : Measurable[m] (fun ω => normalizer θ (p ω)) :=
  measurable_const.add (measurable_const.mul hp)

private theorem normalizer_lower (θ : ℝ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    Real.exp (-|θ|) ≤ normalizer θ p := by
  have h₁ : Real.exp (-|θ|) ≤ 1 := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact neg_nonpos.mpr (abs_nonneg θ)
  have h₂ : Real.exp (-|θ|) ≤ Real.exp θ := Real.exp_le_exp.mpr (neg_abs_le θ)
  calc
    Real.exp (-|θ|) = (1 - p) * Real.exp (-|θ|) + p * Real.exp (-|θ|) := by ring
    _ ≤ (1 - p) * 1 + p * Real.exp θ :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hp₁))
        (mul_le_mul_of_nonneg_left h₂ hp₀)
    _ = normalizer θ p := by unfold normalizer; ring

private theorem normalizer_pos (θ : ℝ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 < normalizer θ p := (Real.exp_pos _).trans_le (normalizer_lower θ hp₀ hp₁)

omit [IsProbabilityMeasure μ] in
private theorem score_sum (θ : ℝ) (t : ℕ) (ω : Ω) :
    score μ X θ t ω = ∑ j ∈ Finset.range t,
      (θ * X j ω - Real.log (normalizer θ (prediction μ X j ω))) := by
  unfold score centeredSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold cumulant normalizer
  ring

private noncomputable def likelihood (μ : Measure Ω) (X : ℕ → Ω → ℝ) (θ : ℝ) (t : ℕ)
    (ω : Ω) : ℝ := Real.exp (score μ X θ t ω)

omit [IsProbabilityMeasure μ] in
private theorem likelihood_measurable (θ : ℝ) (t : ℕ) :
    Measurable[past X t] (likelihood μ X θ t) := by
  unfold likelihood
  simp_rw [score_sum]
  apply Measurable.exp
  refine Finset.measurable_fun_sum _ fun j hj => ?_
  have hjt := Finset.mem_range.mp hj
  have hp := (measurable_prediction (μ := μ) (X := X) j).mono (past_mono hjt.le) le_rfl
  exact (measurable_const.mul (measurable_X_past hjt)).sub (normalizer_measurable hp θ).log

private theorem likelihood_integrable (hX : ∀ t, Measurable (X t))
    (hBool : ∀ t ω, X t ω = 0 ∨ X t ω = 1) (θ : ℝ) (t : ℕ) :
    Integrable (likelihood μ X θ t) μ := by
  apply Integrable.of_bound
    ((likelihood_measurable (μ := μ) (X := X) θ t).mono (past_le hX t) le_rfl).aestronglyMeasurable
    (Real.exp (t * (|θ| + |θ|)))
  filter_upwards with ω
  rw [likelihood, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, score_sum]
  calc
    _ ≤ ∑ _j ∈ Finset.range t, (|θ| + |θ|) := by
      apply Finset.sum_le_sum
      intro j _
      have hp := prediction_bounds (μ := μ) (X := X) j ω
      have hlog := (Real.le_log_iff_exp_le (normalizer_pos θ hp.1 hp.2)).mpr
        (normalizer_lower θ hp.1 hp.2)
      have hobs : θ * X j ω ≤ |θ| := by
        rcases hBool j ω with h | h <;> simp [h, abs_nonneg, le_abs_self]
      linarith
    _ = _ := by simp [nsmul_eq_mul, mul_add]

private theorem condExp_exp_obs (hX : ∀ t, Measurable (X t))
    (hBool : ∀ t ω, X t ω = 0 ∨ X t ω = 1) (θ : ℝ) (t : ℕ) :
    μ[(fun ω => Real.exp (θ * X t ω)) | past X t] =ᵐ[μ]
      fun ω => normalizer θ (prediction μ X t ω) := by
  let c := Real.exp θ - 1
  have hfun : (fun ω => Real.exp (θ * X t ω)) = (fun _ => (1 : ℝ)) + c • X t := by
    funext ω
    rcases hBool t ω with h | h <;> simp [c, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  have hadd := condExp_add (μ := μ) (integrable_const (1 : ℝ))
    ((integrable_X (μ := μ) hX hBool t).smul c) (past X t)
  rw [condExp_const (past_le hX t) 1] at hadd
  refine hadd.trans ?_
  filter_upwards [condExp_smul (μ := μ) c (X t) (past X t), prediction_ae (μ := μ) hX hBool t]
    with ω hs hp
  change 1 + (μ[c • X t | past X t]) ω = normalizer θ (prediction μ X t ω)
  rw [hs, hp]
  rfl

private theorem likelihood_integral (hX : ∀ t, Measurable (X t))
    (hBool : ∀ t ω, X t ω = 0 ∨ X t ω = 1) (θ : ℝ) (t : ℕ) :
    ∫ ω, likelihood μ X θ t ω ∂μ = 1 := by
  induction t with
  | zero => simp [likelihood, score, centeredSum]
  | succ t ih =>
    let A : Ω → ℝ := fun ω => likelihood μ X θ t ω / normalizer θ (prediction μ X t ω)
    let B : Ω → ℝ := fun ω => Real.exp (θ * X t ω)
    have hstep : likelihood μ X θ (t + 1) = A * B := by
      funext ω
      have hp := prediction_bounds (μ := μ) (X := X) t ω
      have hn := normalizer_pos θ hp.1 hp.2
      change Real.exp (score μ X θ (t + 1) ω) =
        Real.exp (score μ X θ t ω) / normalizer θ (prediction μ X t ω) * Real.exp (θ * X t ω)
      rw [score_sum, Finset.sum_range_succ, Real.exp_add, Real.exp_sub, Real.exp_log hn, score_sum]
      ring
    have hA : Measurable[past X t] A :=
      (likelihood_measurable θ t).div (normalizer_measurable (measurable_prediction t) θ)
    have hB : Integrable B μ := by
      refine Integrable.of_bound ((measurable_const.mul (hX t)).exp.aestronglyMeasurable)
        (Real.exp |θ|) (ae_of_all _ fun ω => ?_)
      change ‖Real.exp (θ * X t ω)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      rcases hBool t ω with h | h <;> simp [h, abs_nonneg, le_abs_self]
    have hAB : Integrable (A * B) μ := hstep ▸ likelihood_integrable hX hBool θ (t + 1)
    have hcond : μ[likelihood μ X θ (t + 1) | past X t] =ᵐ[μ] likelihood μ X θ t := by
      rw [hstep]
      refine (condExp_mul_of_stronglyMeasurable_left hA.stronglyMeasurable hAB hB).trans ?_
      filter_upwards [condExp_exp_obs (μ := μ) hX hBool θ t] with ω h
      have hp := prediction_bounds (μ := μ) (X := X) t ω
      change A ω * (μ[(fun ω => Real.exp (θ * X t ω)) | past X t]) ω = _
      rw [h]
      exact div_mul_cancel₀ _ (normalizer_pos θ hp.1 hp.2).ne'
    rw [← integral_condExp (f := likelihood μ X θ (t + 1)) (past_le hX t)]
    exact (integral_congr_ae hcond).trans ih

private theorem one_tail (hX : ∀ t, Measurable (X t))
    (hBool : ∀ t ω, X t ω = 0 ∨ X t ω = 1) (θ : ℝ) (T : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | Real.log (2 / δ) < score μ X θ T ω} ≤ δ / 2 := by
  have hpos : 0 < 2 / δ := by positivity
  have hmarkov : (2 / δ) * μ.real {ω | 2 / δ ≤ likelihood μ X θ T ω} ≤
      ∫ ω, likelihood μ X θ T ω ∂μ := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => (Real.exp_pos (score μ X θ T ω)).le)
    (likelihood_integrable hX hBool θ T) (2 / δ)
  rw [likelihood_integral hX hBool θ T] at hmarkov
  have hset : {ω | Real.log (2 / δ) < score μ X θ T ω} ⊆
      {ω | 2 / δ ≤ likelihood μ X θ T ω} := by
    intro ω hω
    change Real.log (2 / δ) < score μ X θ T ω at hω
    change 2 / δ ≤ Real.exp (score μ X θ T ω)
    rw [← Real.exp_log hpos]
    exact (Real.exp_lt_exp.mpr hω).le
  refine (measureReal_mono hset).trans ?_
  have hbound : μ.real {ω | 2 / δ ≤ likelihood μ X θ T ω} ≤ 1 / (2 / δ) :=
    (le_div_iff₀ hpos).mpr (by rwa [mul_comm])
  simpa [one_div, inv_div] using hbound

end OMA.X_mo_482514

open MeasureTheory Set OMA.S_mo_482514 OMA.X_mo_482514 in
theorem OMA.solution : type_of% @OMA.S_mo_482514.main := by
  intro Ω _ μ _ X hX hBool T δ thetaPlus thetaMinus hδ _ _ _
  change μ.real ({ω | Real.log (2 / δ) < score μ X thetaPlus T ω} ∪
    {ω | Real.log (2 / δ) < score μ X (-thetaMinus) T ω}) ≤ δ
  calc
    _ ≤ μ.real {ω | Real.log (2 / δ) < score μ X thetaPlus T ω} +
        μ.real {ω | Real.log (2 / δ) < score μ X (-thetaMinus) T ω} := measureReal_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add (one_tail hX hBool thetaPlus T hδ) (one_tail hX hBool (-thetaMinus) T hδ)
    _ = δ := by ring
