import OMAStatements.S_mo_483207
import Mathlib

namespace OMA.S_mo_483207

open MeasureTheory Filter
open scoped Interval Topology

private noncomputable def rawG (f : ContinuousMap ℂ ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, z * (Complex.exp ((t : ℂ) * z) * f ((t : ℂ) * z))

private noncomputable def rawR (f : ContinuousMap ℂ ℂ) (z : ℂ) : ℂ :=
  Complex.exp (-z) * rawG f z

private lemma continuous_intervalIntegral_Icc {P : Type*} [TopologicalSpace P]
    (F : P → ℝ → ℂ) (hF : Continuous (Function.uncurry F)) :
    Continuous (fun p : P => ∫ t in (0 : ℝ)..1, F p t) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  have hloc : ∀ t : ℝ, ∃ U : Set P, ∃ V : Set ℝ,
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen V ∧ t ∈ V ∧
      ∀ p ∈ U, ∀ s ∈ V, dist (F p s) (F p₀ t) < ε / 4 := by
    intro t
    have hmem : {q : P × ℝ | dist (F q.1 q.2) (F p₀ t) < ε / 4} ∈ 𝓝 (p₀, t) := by
      have hcont : ContinuousAt (Function.uncurry F) (p₀, t) := hF.continuousAt
      exact (Metric.tendsto_nhds.mp hcont) (ε / 4) hε4
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨U', hU', V', hV', hsub⟩ := hmem
    obtain ⟨U, hUU', hUo, hpU⟩ := mem_nhds_iff.mp hU'
    obtain ⟨V, hVV', hVo, htV⟩ := mem_nhds_iff.mp hV'
    exact ⟨U, V, hUo, hpU, hVo, htV, fun p hp s hs => hsub (Set.mk_mem_prod (hUU' hp) (hVV' hs))⟩
  choose U V hUo hpU hVo htV hdist using hloc
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ t : ℝ, V t := fun t _ => Set.mem_iUnion.mpr ⟨t, htV t⟩
  obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover V hVo hcov
  let U₀ : Set P := ⋂ t ∈ S, U t
  have hU₀_mem : U₀ ∈ 𝓝 p₀ :=
    (isOpen_biInter_finset fun t _ => hUo t).mem_nhds
      (Set.mem_iInter₂.mpr fun t _ => hpU t)
  filter_upwards [hU₀_mem] with p hp
  have hint_p : IntervalIntegrable (F p) volume 0 1 :=
    (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hint_p0 : IntervalIntegrable (F p₀) volume 0 1 :=
    (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_p hint_p0]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖F p t - F p₀ t‖ ≤ ε / 2 := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have htS := hS htIcc
    simp only [Set.mem_iUnion] at htS
    obtain ⟨t₀, ht₀S, htV₀⟩ := htS
    have hpU₀ : p ∈ U t₀ := (Set.mem_iInter₂.mp hp) t₀ ht₀S
    have h1 := hdist t₀ p hpU₀ t htV₀
    have h2 := hdist t₀ p₀ (hpU t₀) t htV₀
    rw [← dist_eq_norm]
    calc dist (F p t) (F p₀ t)
        ≤ dist (F p t) (F p₀ t₀) + dist (F p₀ t₀) (F p₀ t) := dist_triangle _ _ _
      _ = dist (F p t) (F p₀ t₀) + dist (F p₀ t) (F p₀ t₀) := by rw [dist_comm (F p₀ t₀)]
      _ ≤ ε / 4 + ε / 4 := by linarith
      _ = ε / 2 := by ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have h10 : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [h10, mul_one] at hle
  linarith

private lemma continuous_rawR_uncurry :
    Continuous (fun p : ContinuousMap ℂ ℂ × ℂ => rawR p.1 p.2) := by
  have hF : Continuous (Function.uncurry fun (p : ContinuousMap ℂ ℂ × ℂ) (t : ℝ) =>
      p.2 * (Complex.exp ((t : ℂ) * p.2) * p.1 ((t : ℂ) * p.2))) := by
    have hprod : Continuous (fun q : (ContinuousMap ℂ ℂ × ℂ) × ℝ => (q.2 : ℂ) * q.1.2) :=
      (Complex.continuous_ofReal.comp continuous_snd).mul (continuous_snd.comp continuous_fst)
    have heval : Continuous (fun q : (ContinuousMap ℂ ℂ × ℂ) × ℝ =>
        q.1.1 ((q.2 : ℂ) * q.1.2)) :=
      continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk hprod)
    exact (continuous_snd.comp continuous_fst).mul ((Complex.continuous_exp.comp hprod).mul heval)
  have hG : Continuous (fun p : ContinuousMap ℂ ℂ × ℂ => rawG p.1 p.2) :=
    continuous_intervalIntegral_Icc _ hF
  exact (Complex.continuous_exp.comp continuous_snd.neg).mul hG

private noncomputable def rawRMap (f : ContinuousMap ℂ ℂ) : ContinuousMap ℂ ℂ where
  toFun := rawR f
  continuous_toFun := continuous_rawR_uncurry.comp (continuous_const.prodMk continuous_id)

private lemma continuous_rawRMap : Continuous rawRMap :=
  ContinuousMap.continuous_of_continuous_uncurry rawRMap continuous_rawR_uncurry

private lemma hasDerivAt_rawG (f : entire) (z₀ : ℂ) :
    HasDerivAt (rawG f.1) (Complex.exp z₀ * f.1 z₀) z₀ := by
  let h : ℂ → ℂ := fun w => Complex.exp w * f.1 w
  have hh : Differentiable ℂ h := Complex.differentiable_exp.mul f.2
  have hh' : Continuous (deriv h) := hh.deriv.continuous
  let F : ℂ → ℝ → ℂ := fun z t => z * h ((t : ℂ) * z)
  let F' : ℂ → ℝ → ℂ := fun z t => h ((t : ℂ) * z) + z * (deriv h ((t : ℂ) * z) * (t : ℂ))
  have hF_cont : Continuous (Function.uncurry F) := by
    have hmul : Continuous (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) :=
      (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst
    exact continuous_fst.mul (hh.continuous.comp hmul)
  have hF'_cont : Continuous (Function.uncurry F') := by
    have hmul : Continuous (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) :=
      (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst
    exact (hh.continuous.comp hmul).add
      (continuous_fst.mul ((hh'.comp hmul).mul (Complex.continuous_ofReal.comp continuous_snd)))
  have hK : IsCompact (Metric.closedBall z₀ 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall z₀ 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hs : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ one_pos
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Ι 0 1)) :=
    Filter.Eventually.of_forall fun z =>
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z₀) volume 0 1 :=
    (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ι 0 1)) :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ z ∈ Metric.ball z₀ 1, ‖F' z t‖ ≤ C :=
    Filter.Eventually.of_forall fun t ht z hz => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact hC (z, t) ⟨Metric.ball_subset_closedBall hz, ⟨ht.1.le, ht.2⟩⟩
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (fun w => F w t) (F' z t) z :=
    Filter.Eventually.of_forall fun t _ z _ => by
      have h1 : HasDerivAt (fun w : ℂ => (t : ℂ) * w) (t : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (t : ℂ)
      have h2 : HasDerivAt (fun w : ℂ => h ((t : ℂ) * w)) (deriv h ((t : ℂ) * z) * (t : ℂ)) z :=
        (hh ((t : ℂ) * z)).hasDerivAt.comp z h1
      have h3 : HasDerivAt (fun w : ℂ => F w t)
          (1 * h ((t : ℂ) * z) + z * (deriv h ((t : ℂ) * z) * (t : ℂ))) z :=
        (hasDerivAt_id z).mul h2
      simpa [F'] using h3
  have hderiv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  have heval : (∫ t in (0 : ℝ)..1, F' z₀ t) = h z₀ := by
    let ψ : ℝ → ℂ := fun t => (t : ℂ) * h ((t : ℂ) * z₀)
    have hψ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ (F' z₀ t) t := by
      intro t _
      have ht1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have ht2 : HasDerivAt (fun s : ℝ => (s : ℂ) * z₀) z₀ t := by
        simpa using ht1.mul_const z₀
      have hhf := ((hh ((t : ℂ) * z₀)).hasDerivAt.hasFDerivAt).restrictScalars ℝ
      have hcomp : HasDerivAt (fun s : ℝ => h ((s : ℂ) * z₀))
          (deriv h ((t : ℂ) * z₀) * z₀) t := by
        have h0 := hhf.comp_hasDerivAt t ht2
        have hval :
            (ContinuousLinearMap.restrictScalars ℝ
              (ContinuousLinearMap.toSpanSingleton ℂ (deriv h ((t : ℂ) * z₀)))) z₀ =
              deriv h ((t : ℂ) * z₀) * z₀ := by
          simp [mul_comm]
        rw [hval] at h0
        exact h0
      have hmul : HasDerivAt ψ (1 * h ((t : ℂ) * z₀) + (t : ℂ) * (deriv h ((t : ℂ) * z₀) * z₀)) t :=
        ht1.mul hcomp
      convert hmul using 1
      simp only [F']
      ring
    have hint : IntervalIntegrable (F' z₀) volume 0 1 :=
      (hF'_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hψ hint]
    simp [ψ]
  rw [heval] at hderiv
  exact hderiv

private lemma hasDerivAt_rawR (f : entire) (z : ℂ) :
    HasDerivAt (rawR f.1) (f.1 z - rawR f.1 z) z := by
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp (-w)) (-Complex.exp (-z)) z := by
    have h0 : HasDerivAt (fun w : ℂ => Complex.exp (-w)) (Complex.exp (-z) * (-1)) z :=
      (Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_id z).neg
    simpa using h0
  have hmul : HasDerivAt (rawR f.1)
      ((-Complex.exp (-z)) * rawG f.1 z + Complex.exp (-z) * (Complex.exp z * f.1 z)) z :=
    hexp.mul (hasDerivAt_rawG f z)
  convert hmul using 1
  simp only [rawR]
  have hcancel : Complex.exp (-z) * (Complex.exp z * f.1 z) = f.1 z := by
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [hcancel]
  ring

private lemma rawR_add (f g : ContinuousMap ℂ ℂ) (z : ℂ) :
    rawR (f + g) z = rawR f z + rawR g z := by
  simp only [rawR, rawG]
  have hf : IntervalIntegrable
      (fun t : ℝ => z * (Complex.exp ((t : ℂ) * z) * f ((t : ℂ) * z))) volume 0 1 :=
    (continuous_const.mul ((Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).mul
      (f.continuous.comp (Complex.continuous_ofReal.mul continuous_const)))).intervalIntegrable 0 1
  have hg : IntervalIntegrable
      (fun t : ℝ => z * (Complex.exp ((t : ℂ) * z) * g ((t : ℂ) * z))) volume 0 1 :=
    (continuous_const.mul ((Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).mul
      (g.continuous.comp (Complex.continuous_ofReal.mul continuous_const)))).intervalIntegrable 0 1
  have hfun : (fun t : ℝ => z * (Complex.exp ((t : ℂ) * z) * (f + g) ((t : ℂ) * z))) =
      fun t : ℝ => z * (Complex.exp ((t : ℂ) * z) * f ((t : ℂ) * z)) +
        z * (Complex.exp ((t : ℂ) * z) * g ((t : ℂ) * z)) := by
    funext t
    simp [mul_add]
  rw [hfun, intervalIntegral.integral_add hf hg, mul_add]

private lemma rawR_smul (c : ℂ) (f : ContinuousMap ℂ ℂ) (z : ℂ) :
    rawR (c • f) z = c * rawR f z := by
  simp only [rawR, rawG]
  have hfun : (fun t : ℝ => z * (Complex.exp ((t : ℂ) * z) * (c • f) ((t : ℂ) * z))) =
      fun t : ℝ => c * (z * (Complex.exp ((t : ℂ) * z) * f ((t : ℂ) * z))) := by
    funext t
    simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun, intervalIntegral.integral_const_mul]
  ring

private theorem w_main :
    ∃ R : entire →L[ℂ] entire, ∀ (f : entire) (z : ℂ),
      ((R f).1 z = Complex.exp (-z) *
        (∫ t in (0 : ℝ)..1, z * (Complex.exp ((t : ℂ) * z) * f.1 ((t : ℂ) * z)))) ∧
      (R f).1 z + deriv (fun w : ℂ => (R f).1 w) z = f.1 z := by
  let R : entire →L[ℂ] entire :=
    { toFun := fun f => ⟨rawRMap f.1, fun z => (hasDerivAt_rawR f z).differentiableAt⟩
      map_add' := fun f g => by
        apply Subtype.ext
        ext z
        exact rawR_add f.1 g.1 z
      map_smul' := fun c f => by
        apply Subtype.ext
        ext z
        exact rawR_smul c f.1 z
      cont := Continuous.subtype_mk (continuous_rawRMap.comp continuous_subtype_val) _ }
  refine ⟨R, fun f z => ⟨rfl, ?_⟩⟩
  have hd : deriv (fun w : ℂ => (R f).1 w) z = f.1 z - (R f).1 z := (hasDerivAt_rawR f z).deriv
  rw [hd]
  ring

end OMA.S_mo_483207

theorem OMA.solution : type_of% @OMA.S_mo_483207.main := OMA.S_mo_483207.w_main
