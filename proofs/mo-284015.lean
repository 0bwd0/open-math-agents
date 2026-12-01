import OMAStatements.S_mo_284015

namespace Mo284015Proof

open scoped BoundedContinuousFunction
open MeasureTheory

private noncomputable def reBCF {B : Type*} [TopologicalSpace B] (f : B →ᵇ ℂ) : B →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun b => ((f b).re : ℂ), Complex.continuous_ofReal.comp (Complex.continuous_re.comp f.continuous)⟩
    (2 * ‖f‖)
    (fun a b => by
      rw [dist_eq_norm]
      refine (norm_sub_le _ _).trans ?_
      have ha : ‖(((f a).re : ℝ) : ℂ)‖ ≤ ‖f‖ := by
        simpa [Complex.norm_real] using (Complex.abs_re_le_norm (f a)).trans (f.norm_coe_le_norm a)
      have hb : ‖(((f b).re : ℝ) : ℂ)‖ ≤ ‖f‖ := by
        simpa [Complex.norm_real] using (Complex.abs_re_le_norm (f b)).trans (f.norm_coe_le_norm b)
      simpa [ContinuousMap.coe_mk, two_mul] using add_le_add ha hb)

private noncomputable def imBCF {B : Type*} [TopologicalSpace B] (f : B →ᵇ ℂ) : B →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun b => ((f b).im : ℂ), Complex.continuous_ofReal.comp (Complex.continuous_im.comp f.continuous)⟩
    (2 * ‖f‖)
    (fun a b => by
      rw [dist_eq_norm]
      refine (norm_sub_le _ _).trans ?_
      have ha : ‖(((f a).im : ℝ) : ℂ)‖ ≤ ‖f‖ := by
        simpa [Complex.norm_real] using (Complex.abs_im_le_norm (f a)).trans (f.norm_coe_le_norm a)
      have hb : ‖(((f b).im : ℝ) : ℂ)‖ ≤ ‖f‖ := by
        simpa [Complex.norm_real] using (Complex.abs_im_le_norm (f b)).trans (f.norm_coe_le_norm b)
      simpa [ContinuousMap.coe_mk, two_mul] using add_le_add ha hb)

private noncomputable def conjBCF {B : Type*} [TopologicalSpace B] (f : B →ᵇ ℂ) : B →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun b => starRingEnd ℂ (f b), (Complex.continuous_conj).comp f.continuous⟩
    (2 * ‖f‖)
    (fun a b => by
      rw [dist_eq_norm]
      refine (norm_sub_le _ _).trans ?_
      have ha : ‖starRingEnd ℂ (f a)‖ ≤ ‖f‖ := by simpa using f.norm_coe_le_norm a
      have hb : ‖starRingEnd ℂ (f b)‖ ≤ ‖f‖ := by simpa using f.norm_coe_le_norm b
      simpa [ContinuousMap.coe_mk, two_mul] using add_le_add ha hb)

private lemma integrable_of_continuous_compact
    {G E : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (μ : Measure G) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {φ : G → E} (hcont : Continuous φ) : Integrable φ μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact Integrable.of_bound hcont.measurable.aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun γ => hC γ (Set.mem_univ γ)))

private lemma eq_of_continuous_nonneg_integral_zero
    {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (μ : Measure G) [μ.IsOpenPosMeasure] [IsFiniteMeasure μ]
    {φ : G → ℝ} (hcont : Continuous φ) (hnonneg : ∀ γ, 0 ≤ φ γ)
    (hint0 : ∫ γ, φ γ ∂μ = 0) : ∀ γ, φ γ = 0 := by
  have hint : Integrable φ μ := integrable_of_continuous_compact μ hcont
  have hae : φ =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hnonneg hint).mp hint0
  intro γ
  by_contra hne
  have hpos : 0 < φ γ := lt_of_le_of_ne (hnonneg γ) (Ne.symm hne)
  have hopen : IsOpen (φ ⁻¹' Set.Ioi 0) := isOpen_Ioi.preimage hcont
  have hmu : 0 < μ (φ ⁻¹' Set.Ioi 0) := hopen.measure_pos μ ⟨γ, hpos⟩
  have hsub : φ ⁻¹' Set.Ioi 0 ⊆ {x | φ x ≠ 0} := fun x hx => ne_of_gt hx
  have hzero : μ {x | φ x ≠ 0} = 0 := ae_iff.mp hae
  exact (ne_of_gt hmu) (measure_mono_null hsub hzero)

theorem main_proof :
    ∀ {G X B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure]
    [MeasureTheory.IsProbabilityMeasure μ]
    [TopologicalSpace X] [TopologicalSpace B]
    [MulAction G X] [ContinuousSMul G X]
    (q : C(X, B)) (_ : Function.Surjective q)
    (_ : ∀ (γ : G) (x : X), γ • x = x → γ = 1)
    (_ : ∀ (γ : G) (x : X), q (γ • x) = q x)
    (_ : ∀ x y : X, q x = q y → ∃ γ : G, γ • x = y)
    (_ : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ s : ↥U → X, Continuous s ∧
      (∀ u : ↥U, q (s u) = (u : B)) ∧
      Topology.IsEmbedding (fun p : ↥U × G => p.2 • s p.1))
    (S : (B →ᵇ ℂ) →ₗᵢ[ℂ] (X →ᵇ ℂ))
    (hS : ∀ (g : (B →ᵇ ℂ)) (x : X),
      MeasureTheory.integral μ (fun γ : G => S g (γ • x)) = g (q x)),
    ∀ g h : (B →ᵇ ℂ), S (g * h) = S g * S h := by
  intro G X B _ _ _ _ _ _ μ _ _ _ _ _ _ q _ _ _ _ _ S hS g h
  ext x
  have hS1_all : ∀ y : X, S 1 y = 1 := by
    intro y
    have hnorm1 : ‖(1 : B →ᵇ ℂ)‖ ≤ 1 := BoundedContinuousFunction.norm_le (by positivity) |>.mpr (fun _ => by simp)
    have hle1 : ∀ γ : G, ‖S 1 (γ • y)‖ ≤ 1 := fun γ =>
      ((S 1).norm_coe_le_norm (γ • y)).trans (by simpa [S.norm_map] using hnorm1)
    have hre_le : ∀ γ : G, (S 1 (γ • y)).re ≤ 1 := fun γ =>
      (Complex.re_le_norm _).trans (hle1 γ)
    have hcont : Continuous (fun γ : G => S 1 (γ • y)) :=
      (S 1).continuous.comp (continuous_id.smul continuous_const)
    have hintC : Integrable (fun γ : G => S 1 (γ • y)) μ :=
      integrable_of_continuous_compact μ hcont
    have hintRe : Integrable (fun γ : G => (S 1 (γ • y)).re) μ :=
      Complex.reCLM.integrable_comp hintC
    have hint_eq : ∫ γ : G, (1 - (S 1 (γ • y)).re) ∂μ = 0 := by
      have hre_int : ∫ γ : G, (S 1 (γ • y)).re ∂μ = 1 := by
        have hcomp := Complex.reCLM.integral_comp_comm hintC
        change (∫ γ : G, (S 1 (γ • y)).re ∂μ) = (∫ γ : G, S 1 (γ • y) ∂μ).re at hcomp
        rw [hcomp, hS 1 y]
        simp
      rw [integral_sub (integrable_const (1 : ℝ)) hintRe,
        integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
        hre_int, sub_self]
    have hzero := eq_of_continuous_nonneg_integral_zero μ
      (continuous_const.sub (Complex.continuous_re.comp hcont))
      (fun γ => sub_nonneg.mpr (hre_le γ)) hint_eq
    have hre1 : (S 1 ((1 : G) • y)).re = 1 := by
      have h0 := hzero 1
      simp only [Pi.sub_apply, Function.comp_apply, sub_eq_zero] at h0
      exact h0.symm
    have hnorm_sq : (S 1 ((1 : G) • y)).re ^ 2 + (S 1 ((1 : G) • y)).im ^ 2 ≤ 1 := by
      have h1 := hle1 1
      have hsq : ‖S 1 ((1 : G) • y)‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg (S 1 ((1 : G) • y))]
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
      simpa using hsq
    have him0 : (S 1 ((1 : G) • y)).im = 0 := by nlinarith
    have hone : S 1 ((1 : G) • y) = 1 := Complex.ext hre1 him0
    simpa [one_smul] using hone
  have hS_real : ∀ (y : X) (f : B →ᵇ ℂ), (∀ b, (f b).im = 0) → (S f y).im = 0 := by
    intro y f hfim
    set s := (S f y).im
    by_contra hs
    have hbound : ∀ t : ℝ, (s + t) ^ 2 ≤ ‖f‖ ^ 2 + t ^ 2 := by
      intro t
      have hft : ‖f + (t * Complex.I) • (1 : B →ᵇ ℂ)‖ ^ 2 ≤ ‖f‖ ^ 2 + t ^ 2 := by
        have hle_pt : ∀ b : B, ‖(f + (t * Complex.I) • (1 : B →ᵇ ℂ)) b‖ ≤ Real.sqrt (‖f‖ ^ 2 + t ^ 2) := by
          intro b
          have him0 : (f b).im = 0 := hfim b
          have hre : |(f b).re| ≤ ‖f‖ := by
            have := (Complex.abs_re_le_norm (f b)).trans (f.norm_coe_le_norm b)
            simpa using this
          have hsq : ‖f b + t * Complex.I‖ ^ 2 ≤ ‖f‖ ^ 2 + t ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp [him0]
            nlinarith [sq_abs (f b).re, abs_le.mp hre]
          exact Real.le_sqrt_of_sq_le (by simpa using hsq)
        have hn : ‖f + (t * Complex.I) • (1 : B →ᵇ ℂ)‖ ≤ Real.sqrt (‖f‖ ^ 2 + t ^ 2) :=
          BoundedContinuousFunction.norm_le (Real.sqrt_nonneg _) |>.mpr hle_pt
        have hsq := sq_le_sq' (by linarith [norm_nonneg (f + (t * Complex.I) • (1 : B →ᵇ ℂ)), Real.sqrt_nonneg (‖f‖ ^ 2 + t ^ 2)]) hn
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have hSval : S (f + (t * Complex.I) • (1 : B →ᵇ ℂ)) y = S f y + t * Complex.I := by
        simp [map_add, map_smul, hS1_all y]
      have hle_im : (s + t) ^ 2 ≤ ‖S (f + (t * Complex.I) • (1 : B →ᵇ ℂ)) y‖ ^ 2 := by
        rw [hSval, Complex.sq_norm, Complex.normSq_apply]
        simp [s]
        linarith [sq_nonneg (S f y).re]
      have hnormS : ‖S (f + (t * Complex.I) • (1 : B →ᵇ ℂ)) y‖ ^ 2 ≤
          ‖f + (t * Complex.I) • (1 : B →ᵇ ℂ)‖ ^ 2 := by
        have h1 := ((S (f + (t * Complex.I) • (1 : B →ᵇ ℂ))).norm_coe_le_norm y).trans
          (le_of_eq (S.norm_map _))
        exact sq_le_sq' (by linarith [norm_nonneg (S (f + (t * Complex.I) • (1 : B →ᵇ ℂ)) y), norm_nonneg (f + (t * Complex.I) • (1 : B →ᵇ ℂ))]) h1
      exact hle_im.trans (hnormS.trans hft)
    have hbad := hbound ((‖f‖ ^ 2 + 1) / (2 * s))
    have hmul : 2 * s * ((‖f‖ ^ 2 + 1) / (2 * s)) = ‖f‖ ^ 2 + 1 := by field_simp [hs]
    nlinarith [sq_nonneg s]
  have hS_nonneg : ∀ (y : X) (f : B →ᵇ ℂ), (∀ b, (f b).im = 0) → (∀ b, 0 ≤ (f b).re) →
      0 ≤ (S f y).re := by
    intro y f hfim hfre
    let M : ℝ := ‖f‖ / 2
    have hM2 : 2 * M = ‖f‖ := by dsimp [M]; ring
    have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
    have hdiff_norm : ‖f - (M : ℂ) • (1 : B →ᵇ ℂ)‖ ≤ M := by
      refine BoundedContinuousFunction.norm_le hM_nonneg |>.mpr (fun b => ?_)
      have hle : (f b).re ≤ ‖f‖ := (Complex.re_le_norm _).trans (f.norm_coe_le_norm b)
      have h0 : 0 ≤ (f b).re := hfre b
      have him0 : (f b).im = 0 := hfim b
      have heq : (f - (M : ℂ) • (1 : B →ᵇ ℂ)) b = (((f b).re - M : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him0]
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hSdiff : ‖S (f - (M : ℂ) • (1 : B →ᵇ ℂ)) y‖ ≤ M :=
      ((S _).norm_coe_le_norm y).trans ((le_of_eq (S.norm_map _)).trans hdiff_norm)
    have hSval : S (f - (M : ℂ) • (1 : B →ᵇ ℂ)) y = (((S f y).re - M : ℝ) : ℂ) := by
      simp only [map_sub, map_smul, BoundedContinuousFunction.coe_sub,
        BoundedContinuousFunction.coe_smul, Pi.sub_apply, smul_eq_mul, hS1_all y]
      apply Complex.ext <;> simp [hS_real y f hfim]
    rw [hSval, Complex.norm_real, Real.norm_eq_abs, abs_le] at hSdiff
    linarith
  have hS_conj : ∀ (y : X) (f : B →ᵇ ℂ), S (conjBCF f) y = starRingEnd ℂ (S f y) := by
    intro y f
    have hf_decomp : f = reBCF f + Complex.I • imBCF f := by
      ext b; apply Complex.ext <;> simp [reBCF, imBCF]
    have hconj_decomp : conjBCF f = reBCF f - Complex.I • imBCF f := by
      ext b; apply Complex.ext <;> simp [conjBCF, reBCF, imBCF]
    have hre1 : (S (reBCF f) y).im = 0 := hS_real y (reBCF f) (fun b => by simp [reBCF])
    have him1 : (S (imBCF f) y).im = 0 := hS_real y (imBCF f) (fun b => by simp [imBCF])
    conv_lhs => rw [hconj_decomp, map_sub, map_smul]
    conv_rhs => rw [hf_decomp, map_add, map_smul]
    apply Complex.ext <;> simp [hre1, him1]
  have hS_eval : ∀ (y : X) (u : B →ᵇ ℂ), S u y = u (q y) := by
    intro y u
    set b₀ := q y
    set f : B →ᵇ ℂ := u - (u b₀) • (1 : B →ᵇ ℂ)
    set f2 : B →ᵇ ℂ := f * conjBCF f
    have hf2_im : ∀ b, (f2 b).im = 0 := fun b => by
      simp [f2, conjBCF, Complex.mul_conj]
    have hf2_re : ∀ b, 0 ≤ (f2 b).re := fun b => by
      simp [f2, conjBCF, Complex.mul_conj, Complex.normSq_nonneg]
    have hf2_b0 : f2 b₀ = 0 := by
      simp [f2, f, conjBCF]
    have hcont_f2 : Continuous (fun γ : G => S f2 (γ • y)) :=
      (S f2).continuous.comp (continuous_id.smul continuous_const)
    have hintC : Integrable (fun γ : G => S f2 (γ • y)) μ :=
      integrable_of_continuous_compact μ hcont_f2
    have hint_re0 : ∫ γ : G, (S f2 (γ • y)).re ∂μ = 0 := by
      have hcomp := Complex.reCLM.integral_comp_comm hintC
      change (∫ γ : G, (S f2 (γ • y)).re ∂μ) = (∫ γ : G, S f2 (γ • y) ∂μ).re at hcomp
      rw [hcomp, hS f2 y]
      simp [b₀, hf2_b0]
    have hS_f2_re_zero : ∀ γ : G, (S f2 (γ • y)).re = 0 :=
      eq_of_continuous_nonneg_integral_zero μ
        (Complex.continuous_re.comp hcont_f2)
        (fun γ => hS_nonneg (γ • y) f2 hf2_im hf2_re)
        hint_re0
    have hS_f2_zero : S f2 y = 0 := by
      apply Complex.ext
      · simpa using hS_f2_re_zero 1
      · exact hS_real y f2 hf2_im
    set z := S f y
    have hz0 : z = 0 := by
      by_contra hzne
      set t : ℝ := -1 / Complex.normSq z
      set w : B →ᵇ ℂ := (1 : B →ᵇ ℂ) + (t : ℂ) • ((starRingEnd ℂ z) • f + z • conjBCF f) +
        ((t ^ 2 * Complex.normSq z : ℝ) : ℂ) • f2
      have hw_pt : ∀ b : B, w b = ((Complex.normSq (1 + (t : ℂ) * starRingEnd ℂ z * f b) : ℝ) : ℂ) := by
        intro b
        have h2 : f2 b = f b * starRingEnd ℂ (f b) := rfl
        have hconj_b : conjBCF f b = starRingEnd ℂ (f b) := rfl
        simp only [w, BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_one,
          BoundedContinuousFunction.coe_smul, Pi.add_apply, Pi.one_apply, smul_eq_mul, h2, hconj_b]
        rw [Complex.normSq_eq_conj_mul_self]
        push_cast
        simp only [map_add, map_one, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
          RingHom.id_apply]
        have hz_norm : ((Complex.normSq z : ℝ) : ℂ) = z * starRingEnd ℂ z := (Complex.mul_conj z).symm
        rw [hz_norm]
        ring
      have hw_im : ∀ b, (w b).im = 0 := fun b => by rw [hw_pt b]; simp
      have hw_re : ∀ b, 0 ≤ (w b).re := fun b => by rw [hw_pt b]; simp [Complex.normSq_nonneg]
      have hSw_nonneg := hS_nonneg y w hw_im hw_re
      have hSw_val : S w y = 1 + 2 * t * Complex.normSq z := by
        simp only [w, map_add, map_smul, BoundedContinuousFunction.coe_add,
          BoundedContinuousFunction.coe_smul, Pi.add_apply, smul_eq_mul,
          hS1_all y, hS_conj y f, hS_f2_zero, mul_zero, add_zero]
        rw [show S f y = z from rfl]
        have hz_sq : starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
          rw [mul_comm, Complex.mul_conj]
        have hz_sq2 : z * starRingEnd ℂ z = (Complex.normSq z : ℂ) := Complex.mul_conj z
        calc
          1 + (t : ℂ) * (starRingEnd ℂ z * z + z * starRingEnd ℂ z)
              = 1 + (t : ℂ) * ((Complex.normSq z : ℂ) + (Complex.normSq z : ℂ)) := by rw [hz_sq, hz_sq2]
          _ = 1 + 2 * (t : ℂ) * (Complex.normSq z : ℂ) := by ring
      rw [hSw_val] at hSw_nonneg
      have hnz : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hzne).ne'
      have hcalc : (1 + 2 * (t : ℂ) * (Complex.normSq z : ℂ)).re = -1 := by
        have hre : (1 + 2 * (t : ℂ) * (Complex.normSq z : ℂ)).re = 1 + 2 * t * Complex.normSq z := by
          norm_num
        rw [hre]
        dsimp [t]
        field_simp [hnz]
        ring
      rw [hcalc] at hSw_nonneg
      linarith
    have hSf0 : S f y = 0 := hz0
    have hSu : S u y - u b₀ * S 1 y = 0 := by
      simpa [f, map_sub, map_smul] using hSf0
    rw [hS1_all y, mul_one, sub_eq_zero] at hSu
    exact hSu
  simp only [BoundedContinuousFunction.mul_apply, hS_eval]

end Mo284015Proof

theorem OMA.solution : type_of% @OMA.S_mo_284015.main := Mo284015Proof.main_proof
