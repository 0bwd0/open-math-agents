import OMAStatements.S_mo_422484

open MeasureTheory ProbabilityTheory Complex
open scoped InnerProductSpace

namespace OMAX

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def gs (w s : ℝ) (a x : E2) : ℝ :=
  w * (2 * Real.pi * s)⁻¹ * Real.exp (-(‖x - a‖ ^ 2) / (2 * s))

lemma gs_nonneg {w s : ℝ} (hw : 0 ≤ w) (hs : 0 < s) (a x : E2) : 0 ≤ gs w s a x := by
  unfold gs; positivity

lemma gs_meas (w s : ℝ) (a : E2) : Measurable (gs w s a) := by
  unfold gs; fun_prop

lemma integral_gauss (s : ℝ) (hs : 0 < s) (t : E2) :
    ∫ y : E2, cexp (-((1 / (2 * s) : ℝ) : ℂ) * ‖y‖ ^ 2 + I * ⟪t, y⟫_ℝ)
      = (2 * Real.pi * s : ℝ) * cexp (-(s * ‖t‖ ^ 2 / 2 : ℝ)) := by
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace (by simp; positivity)]
  simp only [Fintype.card_fin]
  have h2 : ((2 : ℕ) : ℂ) / 2 = 1 := by norm_num
  rw [h2, Complex.cpow_one]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  congr 1
  · push_cast; field_simp
  · congr 1; push_cast; rw [Complex.I_sq]; field_simp; ring

lemma charFun_gs (w s : ℝ) (hw : 0 ≤ w) (hs : 0 < s) (a t : E2) :
    charFun (volume.withDensity (fun x => ENNReal.ofReal (gs w s a x))) t
      = w * cexp (⟪a, t⟫_ℝ * I - (s * ‖t‖ ^ 2 / 2 : ℝ)) := by
  rw [charFun_apply]
  have hmeas : Measurable (fun x => (gs w s a x).toNNReal) := (gs_meas w s a).real_toNNReal
  rw [show (fun x => ENNReal.ofReal (gs w s a x)) = fun x => ((gs w s a x).toNNReal : ENNReal)
    from rfl, integral_withDensity_eq_integral_smul hmeas]
  rw [← integral_add_right_eq_self _ a]
  have key : ∀ y : E2, (gs w s a (y + a)).toNNReal • cexp (⟪y + a, t⟫_ℝ * I)
      = ((w * (2 * Real.pi * s)⁻¹ : ℝ) * cexp (⟪a, t⟫_ℝ * I)) *
        cexp (-((1 / (2 * s) : ℝ) : ℂ) * ‖y‖ ^ 2 + I * ⟪t, y⟫_ℝ) := by
    intro y
    rw [NNReal.smul_def, Real.coe_toNNReal _ (gs_nonneg hw hs a _), Complex.real_smul]
    unfold gs
    rw [add_sub_cancel_right, inner_add_left, real_inner_comm y t]
    push_cast
    simp only [mul_assoc, ← Complex.exp_add]
    congr 3
    ring
  simp_rw [key]
  rw [integral_const_mul, integral_gauss s hs t]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [sub_eq_add_neg, Complex.exp_add]
  push_cast
  field_simp


lemma dir2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : F → ℝ)
    (hf : ContDiff ℝ 2 f) (x u : F) :
    iteratedFDeriv ℝ 2 f x (fun _ => u) = deriv (deriv (fun t : ℝ => f (x + t • u))) 0 := by
  have hg : (fun t : ℝ => f (x + t • u))
      = (fun z => f (x + z)) ∘ ((ContinuousLinearMap.id ℝ ℝ).smulRight u) := by
    funext t; simp
  rw [show deriv (deriv (fun t : ℝ => f (x + t • u))) 0
      = iteratedDeriv 2 (fun t : ℝ => f (x + t • u)) 0 by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
  have hf' : ContDiff ℝ 2 (fun z => f (x + z)) := hf.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, hg,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hf' 0 le_rfl]
  simp [iteratedFDeriv_comp_add_left]

lemma deriv2_1d (c γ α α' β β' : ℝ) :
    deriv (deriv (fun t : ℝ => c + γ * t ^ 2 +
      Real.log (Real.exp (α + β * t) + Real.exp (α' + β' * t)))) 0
      = 2 * γ + (β - β') ^ 2 * (Real.exp α * Real.exp α' / (Real.exp α + Real.exp α') ^ 2) := by
  set S : ℝ → ℝ := fun t => Real.exp (α + β * t) + Real.exp (α' + β' * t) with hS
  have Spos : ∀ t, 0 < S t := fun t => by simp only [hS]; positivity
  have h1 : ∀ t, HasDerivAt (fun t : ℝ => c + γ * t ^ 2 +
      Real.log (Real.exp (α + β * t) + Real.exp (α' + β' * t)))
      (2 * γ * t + (β * Real.exp (α + β * t) + β' * Real.exp (α' + β' * t)) / S t) t := by
    intro t
    have hE : HasDerivAt S (Real.exp (α + β * t) * β + Real.exp (α' + β' * t) * β') t := by
      have a1 : HasDerivAt (fun t : ℝ => α + β * t) β t := by
        simpa using ((hasDerivAt_id t).const_mul β).const_add α
      have a2 : HasDerivAt (fun t : ℝ => α' + β' * t) β' t := by
        simpa using ((hasDerivAt_id t).const_mul β').const_add α'
      exact a1.exp.add a2.exp
    have hL := hE.log (Spos t).ne'
    have hq : HasDerivAt (fun t : ℝ => γ * t ^ 2) (2 * γ * t) t :=
      ((hasDerivAt_pow 2 t).const_mul γ).congr_deriv (by norm_num; ring)
    exact ((hq.const_add c).add hL).congr_deriv (by ring)
  have hd : deriv (fun t : ℝ => c + γ * t ^ 2 +
      Real.log (Real.exp (α + β * t) + Real.exp (α' + β' * t)))
      = fun t => 2 * γ * t + (β * Real.exp (α + β * t) + β' * Real.exp (α' + β' * t)) / S t := by
    funext t; exact (h1 t).deriv
  rw [hd]
  have a1 : HasDerivAt (fun t : ℝ => α + β * t) β 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul β).const_add α
  have a2 : HasDerivAt (fun t : ℝ => α' + β' * t) β' 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul β').const_add α'
  have hE : HasDerivAt S (Real.exp (α + β * 0) * β + Real.exp (α' + β' * 0) * β') 0 :=
    a1.exp.add a2.exp
  have hN : HasDerivAt (fun t : ℝ => β * Real.exp (α + β * t) + β' * Real.exp (α' + β' * t))
      (β * (Real.exp (α + β * 0) * β) + β' * (Real.exp (α' + β' * 0) * β')) 0 :=
    (a1.exp.const_mul β).add (a2.exp.const_mul β')
  have hlin : HasDerivAt (fun t : ℝ => 2 * γ * t) (2 * γ) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_mul (2 * γ)
  have hD := hlin.add (hN.div hE (Spos 0).ne')
  rw [(show HasDerivAt (fun t : ℝ => 2 * γ * t +
      (β * Real.exp (α + β * t) + β' * Real.exp (α' + β' * t)) / S t) _ 0 from hD).deriv]
  simp only [hS, mul_zero, add_zero]
  have h1 : 0 < Real.exp α := Real.exp_pos _
  have h2 : 0 < Real.exp α' := Real.exp_pos _
  field_simp
  ring


noncomputable def P (s : ℝ) (a : E2) (y : E2) : ℝ := gs (1/2) s a y + gs (1/2) s (-a) y

lemma P_pos {s : ℝ} (hs : 0 < s) (a y : E2) : 0 < P s a y := by
  unfold P gs; positivity

lemma P_contDiff (s : ℝ) (a : E2) : ContDiff ℝ 2 (P s a) := by
  unfold P gs
  have h1 : ContDiff ℝ 2 (fun y : E2 => ‖y - a‖ ^ 2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have h2 : ContDiff ℝ 2 (fun y : E2 => ‖y - -a‖ ^ 2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  fun_prop

lemma norm_line (x u v : E2) (t : ℝ) :
    ‖x + t • u - v‖ ^ 2 = ‖x - v‖ ^ 2 + 2 * t * ⟪x - v, u⟫_ℝ + t ^ 2 * ‖u‖ ^ 2 := by
  rw [show x + t • u - v = (x - v) + t • u by abel, norm_add_sq_real, inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma exp_line {s : ℝ} (hs : 0 < s) (x u v : E2) (t : ℝ) :
    Real.exp (-(‖x + t • u - v‖ ^ 2) / (2 * s))
      = Real.exp (-‖u‖ ^ 2 / (2 * s) * t ^ 2) *
        Real.exp (-‖x - v‖ ^ 2 / (2 * s) + -⟪x - v, u⟫_ℝ / s * t) := by
  rw [← Real.exp_add, norm_line]
  congr 1
  field_simp
  ring

lemma P_line {s : ℝ} (hs : 0 < s) (a x u : E2) :
    (fun t : ℝ => Real.log (P s a (x + t • u))) = fun t =>
      Real.log (1 / 2 * (2 * Real.pi * s)⁻¹) + (-‖u‖ ^ 2 / (2 * s)) * t ^ 2 +
      Real.log (Real.exp (-‖x - a‖ ^ 2 / (2 * s) + -⟪x - a, u⟫_ℝ / s * t) +
        Real.exp (-‖x - -a‖ ^ 2 / (2 * s) + -⟪x - -a, u⟫_ℝ / s * t)) := by
  funext t
  unfold P gs
  rw [exp_line hs, exp_line hs]
  rw [show 1 / 2 * (2 * Real.pi * s)⁻¹ *
        (Real.exp (-‖u‖ ^ 2 / (2 * s) * t ^ 2) *
          Real.exp (-‖x - a‖ ^ 2 / (2 * s) + -⟪x - a, u⟫_ℝ / s * t)) +
      1 / 2 * (2 * Real.pi * s)⁻¹ *
        (Real.exp (-‖u‖ ^ 2 / (2 * s) * t ^ 2) *
          Real.exp (-‖x - -a‖ ^ 2 / (2 * s) + -⟪x - -a, u⟫_ℝ / s * t))
      = (1 / 2 * (2 * Real.pi * s)⁻¹ * Real.exp (-‖u‖ ^ 2 / (2 * s) * t ^ 2)) *
        (Real.exp (-‖x - a‖ ^ 2 / (2 * s) + -⟪x - a, u⟫_ℝ / s * t) +
          Real.exp (-‖x - -a‖ ^ 2 / (2 * s) + -⟪x - -a, u⟫_ℝ / s * t)) by ring]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp]

lemma curv_P_eq {s : ℝ} (hs : 0 < s) (a x u : E2) :
      OMA.S_mo_422484.curvature (P s a) x u = ‖u‖ ^ 2 / s - (2 * ⟪a, u⟫_ℝ / s) ^ 2 *
        (Real.exp (-‖x - a‖ ^ 2 / (2 * s)) * Real.exp (-‖x - -a‖ ^ 2 / (2 * s)) /
          (Real.exp (-‖x - a‖ ^ 2 / (2 * s)) + Real.exp (-‖x - -a‖ ^ 2 / (2 * s))) ^ 2) := by
  unfold OMA.S_mo_422484.curvature
  have hc : ContDiff ℝ 2 (fun y => Real.log (P s a y)) :=
    (P_contDiff s a).log (fun y => (P_pos hs a y).ne')
  rw [dir2 _ hc, P_line hs, deriv2_1d]
  have hb : -⟪x - a, u⟫_ℝ / s - -⟪x - -a, u⟫_ℝ / s = 2 * ⟪a, u⟫_ℝ / s := by
    rw [inner_sub_left, inner_sub_left, inner_neg_left]; ring
  rw [hb]; field_simp; ring

lemma curv_P {s : ℝ} (hs : 0 < s) (a x u : E2) :
    ∃ k : ℝ, 0 ≤ k ∧ k ≤ 1 / 4 ∧
      OMA.S_mo_422484.curvature (P s a) x u = ‖u‖ ^ 2 / s - (2 * ⟪a, u⟫_ℝ / s) ^ 2 * k := by
  unfold OMA.S_mo_422484.curvature
  have hc : ContDiff ℝ 2 (fun y => Real.log (P s a y)) :=
    (P_contDiff s a).log (fun y => (P_pos hs a y).ne')
  rw [dir2 _ hc, P_line hs, deriv2_1d]
  set e1 := Real.exp (-‖x - a‖ ^ 2 / (2 * s))
  set e2 := Real.exp (-‖x - -a‖ ^ 2 / (2 * s))
  have he1 : 0 < e1 := Real.exp_pos _
  have he2 : 0 < e2 := Real.exp_pos _
  refine ⟨e1 * e2 / (e1 + e2) ^ 2, by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (e1 - e2)]
  · have hb : -⟪x - a, u⟫_ℝ / s - -⟪x - -a, u⟫_ℝ / s = 2 * ⟪a, u⟫_ℝ / s := by
      rw [inner_sub_left, inner_sub_left, inner_neg_left]; ring
    rw [hb]; field_simp; ring


lemma gs_integrable {w s : ℝ} (hs : 0 < s) (a : E2) : Integrable (gs w s a) := by
  have hb : 0 < (((1 / (2 * s) : ℝ)) : ℂ).re := by simp; positivity
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb 0
    (0 : E2)).norm
  have h' : Integrable (fun v : E2 => Real.exp (-(‖v‖ ^ 2) / (2 * s))) := by
    refine h.congr (ae_of_all _ fun v => ?_)
    simp only [zero_mul, add_zero, Complex.norm_exp]
    congr 1
    rw [show -((((1 / (2 * s) : ℝ)) : ℂ)) * (‖v‖ : ℂ) ^ 2 = (((-(1 / (2 * s)) * ‖v‖ ^ 2 : ℝ)) : ℂ)
      by push_cast; ring, Complex.ofReal_re]
    ring
  have := (h'.comp_sub_right a).const_mul (w * (2 * Real.pi * s)⁻¹)
  exact this

instance gs_fin {w s : ℝ} [Fact (0 < s)] (a : E2) :
    IsFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (gs w s a x))) :=
  isFiniteMeasure_withDensity_ofReal (gs_integrable Fact.out a).2

lemma integrable_char (μ : Measure E2) [IsFiniteMeasure μ] (t : E2) :
    Integrable (fun x : E2 => cexp (⟪x, t⟫_ℝ * I)) μ :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop)
    (ae_of_all _ fun x => by rw [Complex.norm_exp_ofReal_mul_I])

lemma P_density (s : ℝ) (hs : 0 < s) (a : E2) :
    OMA.S_mo_422484.density volume (P s a)
      = volume.withDensity (fun x => ENNReal.ofReal (gs (1/2) s a x)) +
        volume.withDensity (fun x => ENNReal.ofReal (gs (1/2) s (-a) x)) := by
  unfold OMA.S_mo_422484.density P
  have hm : Measurable (fun x => ENNReal.ofReal (gs (1/2) s a x)) :=
    ENNReal.measurable_ofReal.comp (gs_meas _ _ _)
  rw [← withDensity_add_left hm]
  congr 1
  funext x
  simp only [Pi.add_apply]
  rw [ENNReal.ofReal_add (gs_nonneg (by norm_num) hs _ _) (gs_nonneg (by norm_num) hs _ _)]

lemma charFun_P (s : ℝ) [Fact (0 < s)] (a t : E2) :
    charFun (OMA.S_mo_422484.density volume (P s a)) t
      = 1/2 * cexp (⟪a, t⟫_ℝ * I - (s * ‖t‖ ^ 2 / 2 : ℝ))
        + 1/2 * cexp (⟪-a, t⟫_ℝ * I - (s * ‖t‖ ^ 2 / 2 : ℝ)) := by
  have hs : 0 < s := Fact.out
  rw [P_density s hs, charFun_apply, integral_add_measure (integrable_char _ t)
    (integrable_char _ t), ← charFun_apply, ← charFun_apply,
    charFun_gs _ _ (by norm_num) hs, charFun_gs _ _ (by norm_num) hs]
  push_cast; ring

instance P_fin (s : ℝ) [Fact (0 < s)] (a : E2) :
    IsFiniteMeasure (OMA.S_mo_422484.density volume (P s a)) := by
  rw [P_density s Fact.out]; infer_instance

lemma P_prob (s : ℝ) [Fact (0 < s)] (a : E2) :
    IsProbabilityMeasure (OMA.S_mo_422484.density volume (P s a)) := by
  constructor
  have h := charFun_zero (OMA.S_mo_422484.density volume (P s a))
  rw [charFun_P] at h
  simp at h
  have h1 : (OMA.S_mo_422484.density volume (P s a)).real Set.univ = 1 := by
    have : ((OMA.S_mo_422484.density volume (P s a)).real Set.univ : ℂ) = 1 := by
      rw [← h]; norm_num
    exact_mod_cast this
  rw [measureReal_def] at h1
  have hf := measure_ne_top (OMA.S_mo_422484.density volume (P s a)) Set.univ
  rw [← ENNReal.ofReal_toReal hf, h1, ENNReal.ofReal_one]

instance : Fact ((0:ℝ) < 1) := ⟨by norm_num⟩
instance : Fact ((0:ℝ) < 2) := ⟨by norm_num⟩

lemma conv_eq (a : E2) :
    OMA.S_mo_422484.density volume (P 2 a)
      = OMA.S_mo_422484.density volume (P 1 a) ∗ stdGaussian E2 := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv, charFun_P, charFun_P, charFun_stdGaussian]
  rw [add_mul, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2 <;> [congr 1; congr 1] <;> push_cast <;> ring

lemma curv_P_zero {s : ℝ} (hs : 0 < s) (a u : E2) :
    OMA.S_mo_422484.curvature (P s a) 0 u = ‖u‖ ^ 2 / s - (⟪a, u⟫_ℝ / s) ^ 2 := by
  rw [curv_P_eq hs]
  simp only [zero_sub, neg_neg, norm_neg]
  have he : 0 < Real.exp (-‖a‖ ^ 2 / (2 * s)) := Real.exp_pos _
  field_simp
  ring

end OMAX

open OMAX in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422484.main) := by
  intro h
  let a : E2 := EuclideanSpace.single 0 2
  let u0 : E2 := EuclideanSpace.single 1 1
  let B : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun u v => ⟪u, v⟫_ℝ - ⟪a, u⟫_ℝ * ⟪a, v⟫_ℝ)
    (by intros; simp only [inner_add_left, inner_add_right]; ring)
    (by intros; simp only [real_inner_smul_left, real_inner_smul_right, smul_eq_mul]; ring)
    (by intros; simp only [inner_add_right]; ring)
    (by intros; simp only [real_inner_smul_right, smul_eq_mul]; ring)
  let L : E2 →L[ℝ] E2 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E2 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E2 →L[ℝ] ℝ)).toLinearMap ∘ₗ B)
  have hL : ∀ u v, L u v = ⟪u, v⟫_ℝ - ⟪a, u⟫_ℝ * ⟪a, v⟫_ℝ := by
    intro u v; rfl
  have haa : ⟪a, a⟫_ℝ = 4 := by simp [a]; norm_num
  have hau : ⟪a, u0⟫_ℝ = 0 := by
    simp only [a, u0]; rw [EuclideanSpace.inner_single_left]; simp
  have huu : ⟪u0, u0⟫_ℝ = 1 := by simp [u0]
  have hna : ‖a‖ ^ 2 = 4 := by rw [← real_inner_self_eq_norm_sq, haa]
  have hnu : ‖u0‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, huu]
  have key := h E2 volume (stdGaussian E2) (P 1 a) (P 2 a) L inferInstance inferInstance
    integral_id_stdGaussian
    (by
      intro u hu
      rw [covarianceBilin_stdGaussian]
      show 0 < ⟪u, u⟫_ℝ
      rw [real_inner_self_eq_norm_sq]
      have : 0 < ‖u‖ := norm_pos_iff.mpr hu
      positivity)
    (by intro u v; rw [hL, hL, real_inner_comm]; ring)
    ⟨a, by rw [hL, haa]; norm_num⟩
    (P_contDiff 1 a) (P_pos one_pos a) (P_prob 1 a)
    ⟨0, a, by rw [curv_P_zero one_pos, hna, haa]; norm_num⟩
    (by
      intro x u
      obtain ⟨k, hk0, hk1, hk⟩ := curv_P one_pos a x u
      rw [hk, hL, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ⟪a, u⟫_ℝ])
    (P_contDiff 2 a) (P_pos two_pos a) (conv_eq a) 0 u0
  rw [hL, curv_P_zero two_pos, hau, huu, hnu] at key
  norm_num at key
