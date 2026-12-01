import OMAStatements.S_mo_97434

namespace OMA.D_mo_97434

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_97434
open scoped NNReal Topology ENNReal

noncomputable def qApprox (t : ℝ≥0) (n : ℕ) : ℚ≥0 :=
  (Nat.ceil ((t : ℝ) * ((n : ℝ) + 1)) : ℚ≥0) / ((n : ℚ≥0) + 1)

lemma coe_qApprox (t : ℝ≥0) (n : ℕ) :
    ((qApprox t n : ℚ≥0) : ℝ) = (Nat.ceil ((t : ℝ) * ((n : ℝ) + 1)) : ℝ) / ((n : ℝ) + 1) := by
  simp [qApprox]

lemma tendsto_qApprox (t : ℝ≥0) :
    Tendsto (fun n => ((qApprox t n : ℚ≥0) : ℝ≥0)) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  have hle : ∀ n : ℕ, (t : ℝ) ≤ ((qApprox t n : ℚ≥0) : ℝ) := by
    intro n
    rw [coe_qApprox, le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  have hlt : ∀ n : ℕ, ((qApprox t n : ℚ≥0) : ℝ) ≤ (t : ℝ) + 1 / ((n : ℝ) + 1) := by
    intro n
    rw [coe_qApprox]
    have hc : ((Nat.ceil ((t : ℝ) * ((n : ℝ) + 1)) : ℕ) : ℝ) <
        (t : ℝ) * ((n : ℝ) + 1) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) * ((n : ℝ) + 1) = 1 :=
      one_div_mul_cancel (by positivity)
    nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hle hlt
  have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.add hzero

lemma aemeasurable_paths_of_isBrownianReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsBrownianReal X P) :
    AEMeasurable (fun ω (t : ℝ≥0) => X t ω) P := by
  let Xm : ℚ≥0 → Ω → ℝ := fun q => (hX.aemeasurable (q : ℝ≥0)).mk (X (q : ℝ≥0))
  have hm_meas : ∀ q : ℚ≥0, Measurable (Xm q) := fun q =>
    (hX.aemeasurable (q : ℝ≥0)).measurable_mk
  have hae_q : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, X (q : ℝ≥0) ω = Xm q ω := by
    rw [ae_all_iff]
    intro q
    exact (hX.aemeasurable (q : ℝ≥0)).ae_eq_mk
  let Xlim : Ω → ℝ≥0 → ℝ := fun ω t =>
    (Filter.liminf (fun n => (Xm (qApprox t n) ω : EReal)) atTop).toReal
  have hXlim_meas : Measurable Xlim := by
    refine measurable_pi_lambda _ fun t => ?_
    refine Measurable.ereal_toReal ?_
    exact Measurable.liminf fun n => continuous_coe_real_ereal.measurable.comp (hm_meas _)
  refine ⟨Xlim, hXlim_meas, ?_⟩
  filter_upwards [hX.cont, hae_q] with ω hcont hq
  ext t
  have htend : Tendsto (fun n => Xm (qApprox t n) ω) atTop (𝓝 (X t ω)) := by
    have heq : (fun n => Xm (qApprox t n) ω) = fun n => X ((qApprox t n : ℚ≥0) : ℝ≥0) ω :=
      funext fun n => (hq (qApprox t n)).symm
    rw [heq]
    exact (hcont.continuousAt).tendsto.comp (tendsto_qApprox t)
  have htendE : Tendsto (fun n => (Xm (qApprox t n) ω : EReal)) atTop (𝓝 (X t ω : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp htend
  dsimp [Xlim]
  rw [htendE.liminf_eq, EReal.toReal_coe]

lemma map_paths_eq_of_isBrownianReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : ℝ≥0 → Ω → ℝ) (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P) :
    P.map (fun ω => (X · ω)) = P.map (fun ω => (Y · ω)) := by
  have : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  rw [map_eq_iff_forall_finset_map_restrict_eq
    (aemeasurable_paths_of_isBrownianReal P X hX)
    (aemeasurable_paths_of_isBrownianReal P Y hY)]
  intro I
  rw [(hX.hasLaw I).map_eq, (hY.hasLaw I).map_eq]

lemma measurable_delayed {τ : ℝ≥0} {A : Set (ℝ≥0 → ℝ)} (hA : MeasurableSet A) :
    MeasurableSet (delayed τ A) := by
  change MeasurableSet ((fun (w : ℝ≥0 → ℝ) (t : ℝ≥0) => w (t - τ)) ⁻¹' A)
  refine hA.preimage ?_
  exact measurable_pi_lambda _ fun t => measurable_pi_apply (t - τ)

lemma indepFun_shift_eval {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsPreBrownianReal B P) (τ : ℝ≥0) :
    IndepFun (fun ω (t : ℝ≥0) => B (τ + t) ω - B τ ω) (fun ω => B τ ω) P := by
  have h := hB.indepFun_shift τ
  exact h.comp measurable_id (measurable_pi_apply (⟨τ, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic τ))

lemma markov_formula {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ε τ : ℝ≥0) (hτ0 : 0 < τ) (hτε : τ < ε)
    (A : Set (ℝ≥0 → ℝ)) (hA : MeasurableSet A) (hdep : DependsOnlyAfter ε A) (x : ℝ) :
    prob P B x A =
      ∫ y : ℝ, prob P B (x + y) (delayed τ A) *
        (Real.exp (-y ^ 2 / (2 * (τ : ℝ))) / Real.sqrt (2 * Real.pi * (τ : ℝ))) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let B' : ℝ≥0 → Ω → ℝ := fun t ω => B (τ + t) ω - B τ ω
  have hB' : IsBrownianReal B' P := hB.shift τ
  let W : Ω → (ℝ≥0 → ℝ) := fun ω t => B' t ω
  let W0 : Ω → (ℝ≥0 → ℝ) := fun ω t => B t ω
  let Y : Ω → ℝ := fun ω => B τ ω
  have hW_ae : AEMeasurable W P := aemeasurable_paths_of_isBrownianReal P B' hB'
  have hW0_ae : AEMeasurable W0 P := aemeasurable_paths_of_isBrownianReal P B hB
  have hY_ae : AEMeasurable Y P := hB.aemeasurable τ
  have hIndep : IndepFun W Y P := indepFun_shift_eval P B hB.toIsPreBrownianReal τ
  have hmap_W : P.map W = P.map W0 := map_paths_eq_of_isBrownianReal P B' B hB' hB
  have hmap_Y : P.map Y = gaussianReal 0 τ := (hB.hasLaw_eval τ).map_eq
  let S : Set ((ℝ≥0 → ℝ) × ℝ) := {p | (fun t : ℝ≥0 => x + p.2 + p.1 t) ∈ delayed τ A}
  have hS_meas : MeasurableSet S := by
    have hmap : Measurable (fun p : (ℝ≥0 → ℝ) × ℝ => fun t : ℝ≥0 => x + p.2 + p.1 t) := by
      refine measurable_pi_lambda _ fun t => ?_
      exact (measurable_const.add measurable_snd).add ((measurable_pi_apply t).comp measurable_fst)
    exact (measurable_delayed hA).preimage hmap
  have hevent : {ω | (fun t : ℝ≥0 => x + B t ω) ∈ A} = {ω | (W ω, Y ω) ∈ S} := by
    ext ω
    change ((fun t : ℝ≥0 => x + B t ω) ∈ A) ↔
      ((fun t : ℝ≥0 => x + B τ ω + B' (t - τ) ω) ∈ A)
    refine hdep _ _ fun t ht => ?_
    have hτt : τ ≤ t := hτε.le.trans ht.le
    dsimp [B']
    rw [add_tsub_cancel_of_le hτt]
    ring
  have hprod : P {ω | (W ω, Y ω) ∈ S} =
      ∫⁻ y : ℝ, (P.map W0) ((fun w => (w, y)) ⁻¹' S) ∂(gaussianReal 0 τ) := by
    have h1 : P {ω | (W ω, Y ω) ∈ S} = (P.map (fun ω => (W ω, Y ω))) S :=
      (Measure.map_apply_of_aemeasurable (hW_ae.prodMk hY_ae) hS_meas).symm
    rw [h1, hIndep.map_prod_eq_prod_map_map hW_ae hY_ae, hmap_W, hmap_Y,
      Measure.prod_apply_symm hS_meas]
  have hfiber : ∀ y : ℝ,
      (P.map W0) ((fun w => (w, y)) ⁻¹' S) = P {ω | (fun t : ℝ≥0 => (x + y) + B t ω) ∈ delayed τ A} := by
    intro y
    have hpre : MeasurableSet ((fun w => (w, y)) ⁻¹' S) :=
      hS_meas.preimage (measurable_id.prodMk measurable_const)
    rw [Measure.map_apply_of_aemeasurable hW0_ae hpre]
    rfl
  let f : ℝ → ℝ≥0∞ := fun y => (P.map W0) ((fun w => (w, y)) ⁻¹' S)
  have hf_meas : Measurable f := measurable_measure_prodMk_right hS_meas
  have hf_fin : ∀ᵐ y ∂(gaussianReal 0 τ), f y < ∞ :=
    Eventually.of_forall fun y => measure_lt_top _ _
  have hprob_eq : prob P B x A = ∫ y : ℝ, (f y).toReal ∂(gaussianReal 0 τ) := by
    dsimp [prob]
    rw [hevent, hprod]
    exact (integral_toReal hf_meas.aemeasurable hf_fin).symm
  rw [hprob_eq, integral_gaussianReal_eq_integral_smul hτ0.ne']
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp [f]
  rw [hfiber y]
  change gaussianPDFReal 0 τ y * prob P B (x + y) (delayed τ A) =
    prob P B (x + y) (delayed τ A) *
      (Real.exp (-y ^ 2 / (2 * (τ : ℝ))) / Real.sqrt (2 * Real.pi * (τ : ℝ)))
  rw [gaussianPDFReal_def]
  dsimp only
  rw [sub_zero]
  ring

end OMA.D_mo_97434

theorem OMA.solution : type_of% @OMA.S_mo_97434.main := by
  intro Ω _ P B hB ε τ hτ0 hτε A hA hdep x
  exact OMA.D_mo_97434.markov_formula P B hB ε τ hτ0 hτε A hA hdep x
