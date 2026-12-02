import OMAStatements.S_mo_378906

-- Credit: @Oceanswave

/-!
Disproof of the existence of monotone functions `f, g` on `[0, 1]` satisfying
both integral equations. Let `K(x, y) = (f x / g y) * exp (f x / g y)`.
Multiplying the first equation by `f x` and integrating over `x ∈ [0, 1]`,
and multiplying the second equation by `g y` and integrating over `y ∈ [0, 1]`,
Fubini's theorem yields `∬ K(x, y) (x - y) dx dy = 0`, i.e.,
`∬ K(x, y) (x - 1/2) dx dy + ∬ K(x, y) (1/2 - y) dx dy = 0`.
By symmetry under `t ↦ 1 - t`, the antitone factor `y ↦ K(x, y)` makes the
second double integral nonnegative, while the monotone factor `x ↦ K(x, y)`
makes the first double integral strictly positive because subtracting the first
equation at `x = 1/4` and `x = 3/4` forces `f (1/4) < f (3/4)`.
-/

namespace OMA.P378906

open MeasureTheory

lemma two_mul_integral_mul_sub_half (h : ℝ → ℝ) (hh : IntervalIntegrable h volume 0 1) :
    2 * ∫ t in (0 : ℝ)..1, h t * (t - 1 / 2) =
      ∫ t in (0 : ℝ)..1, (h t - h (1 - t)) * (t - 1 / 2) := by
  have hint1 : IntervalIntegrable (fun t => h t * (t - 1 / 2)) volume 0 1 :=
    hh.mul_continuousOn (by fun_prop)
  have hcomp : ∫ t in (0 : ℝ)..1, h (1 - t) * (1 - t - 1 / 2) =
      ∫ t in (0 : ℝ)..1, h t * (t - 1 / 2) := by
    have := intervalIntegral.integral_comp_sub_left (fun t => h t * (t - 1 / 2)) (1 : ℝ)
      (a := 0) (b := 1)
    simpa using this
  have hint2 : IntervalIntegrable (fun t => h (1 - t) * (1 - t - 1 / 2)) volume 0 1 := by
    have hsub := (hint1.comp_sub_left 1).symm
    simpa using hsub
  have hadd : ∫ t in (0 : ℝ)..1, (h t * (t - 1 / 2) + h (1 - t) * (1 - t - 1 / 2)) =
      2 * ∫ t in (0 : ℝ)..1, h t * (t - 1 / 2) := by
    rw [intervalIntegral.integral_add hint1 hint2, hcomp]
    ring
  rw [← hadd]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

lemma intervalIntegrable_symm_diff (h : ℝ → ℝ) (hh : IntervalIntegrable h volume 0 1) :
    IntervalIntegrable (fun t => (h t - h (1 - t)) * (t - 1 / 2)) volume 0 1 := by
  have hint1 : IntervalIntegrable (fun t => h t * (t - 1 / 2)) volume 0 1 :=
    hh.mul_continuousOn (by fun_prop)
  have hint2 : IntervalIntegrable (fun t => h (1 - t) * (1 - t - 1 / 2)) volume 0 1 := by
    have hsub := (hint1.comp_sub_left 1).symm
    simpa using hsub
  have heq : (fun t => (h t - h (1 - t)) * (t - 1 / 2)) =
      fun t => h t * (t - 1 / 2) + h (1 - t) * (1 - t - 1 / 2) := by
    ext t
    ring
  rw [heq]
  exact hint1.add hint2

end OMA.P378906

open MeasureTheory OMA.P378906 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378906.main) := by
  rintro ⟨f, g, hf_mono, hg_mono, _, hg0, hf_nonneg, hg_pos, heq1, heq2⟩
  have hf_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ f 1 := fun x hx =>
    hf_mono hx ⟨by norm_num, le_rfl⟩ hx.2
  have hg_ge : ∀ y ∈ Set.Icc (0 : ℝ) 1, 1 ≤ g y := fun y hy => by
    rw [← hg0]
    exact hg_mono ⟨le_rfl, by norm_num⟩ hy hy.1
  have hg_le : ∀ y ∈ Set.Icc (0 : ℝ) 1, g y ≤ g 1 := fun y hy =>
    hg_mono hy ⟨by norm_num, le_rfl⟩ hy.2
  have hg1_pos : 0 < g 1 := hg_pos 1 ⟨by norm_num, le_rfl⟩
  have hf1_nonneg : 0 ≤ f 1 := hf_nonneg 1 ⟨by norm_num, le_rfl⟩
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hμ₁_fin : IsFiniteMeasure μ₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let μ₂ : Measure (ℝ × ℝ) := μ₁.prod μ₁
  have hμ₁_real : μ₁.real Set.univ = 1 := by
    change (μ₁ Set.univ).toReal = 1
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  have hf_aem : AEStronglyMeasurable f μ₁ :=
    ((hf_mono.integrableOn_isCompact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable
  have hg_aem : AEStronglyMeasurable g μ₁ :=
    ((hg_mono.integrableOn_isCompact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable
  have int_of_bound_1 : ∀ (h : ℝ → ℝ) (C : ℝ), AEStronglyMeasurable h μ₁ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ C) → IntervalIntegrable h volume 0 1 := by
    intro h C hae hC
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (integrable_const C).mono' hae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
      simpa [Real.norm_eq_abs] using hC t (Set.Ioc_subset_Icc_self ht))
  have int_of_bound_2 : ∀ (H : ℝ × ℝ → ℝ) (C : ℝ), AEStronglyMeasurable H μ₂ →
      (∀ p : ℝ × ℝ, p.1 ∈ Set.Icc (0 : ℝ) 1 → p.2 ∈ Set.Icc (0 : ℝ) 1 → |H p| ≤ C) →
      Integrable H μ₂ := by
    intro H C hae hC
    have hμ₂_eq : μ₂ = (volume.prod volume).restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) :=
      Measure.prod_restrict _ _
    have hae_mem : ∀ᵐ p ∂μ₂, p ∈ Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1 := by
      rw [hμ₂_eq]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    exact (integrable_const C).mono' hae (hae_mem.mono fun p hp => by
      simpa [Real.norm_eq_abs] using hC p (Set.Ioc_subset_Icc_self hp.1) (Set.Ioc_subset_Icc_self hp.2))
  -- Step 1: f (1/4) < f (3/4) by subtracting the first integral equation at x = 1/4 and x = 3/4.
  have h14_mem : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h34_mem : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hf_strict : f (1 / 4) < f (3 / 4) := by
    have hle : f (1 / 4) ≤ f (3 / 4) := hf_mono h14_mem h34_mem (by norm_num)
    refine lt_of_le_of_ne hle fun heq => ?_
    let c : ℝ := f (1 / 4)
    have hc_nonneg : 0 ≤ c := hf_nonneg (1 / 4) h14_mem
    have h1 := heq1 (1 / 4) h14_mem
    have h3 := heq1 (3 / 4) h34_mem
    rw [← heq] at h3
    have hint : ∀ r : ℝ, IntervalIntegrable
        (fun y => 1 / g y * Real.exp (c / g y) * (r + c / g y - c)) volume 0 1 := by
      intro r
      have hdiv : AEStronglyMeasurable (fun y => 1 / g y) μ₁ :=
        aestronglyMeasurable_const.div₀ hg_aem
      have hcdiv : AEStronglyMeasurable (fun y => c / g y) μ₁ :=
        aestronglyMeasurable_const.div₀ hg_aem
      have hexp : AEStronglyMeasurable (fun y => Real.exp (c / g y)) μ₁ :=
        Real.continuous_exp.comp_aestronglyMeasurable hcdiv
      have hae : AEStronglyMeasurable
          (fun y => 1 / g y * Real.exp (c / g y) * (r + c / g y - c)) μ₁ :=
        (hdiv.mul hexp).mul ((aestronglyMeasurable_const.add hcdiv).sub aestronglyMeasurable_const)
      refine int_of_bound_1 _ (Real.exp c * (|r| + c + c)) hae fun y hy => ?_
      have hgy1 : 1 ≤ g y := hg_ge y hy
      have hgy_pos : 0 < g y := hg_pos y hy
      have hinv_le : 1 / g y ≤ 1 := by rw [div_le_one hgy_pos]; exact hgy1
      have hcdiv_le : c / g y ≤ c := div_le_self hc_nonneg hgy1
      have hexp_le : Real.exp (c / g y) ≤ Real.exp c := Real.exp_le_exp.mpr hcdiv_le
      have hterm1 : |1 / g y * Real.exp (c / g y)| ≤ Real.exp c := by
        rw [abs_of_nonneg (by positivity)]
        calc 1 / g y * Real.exp (c / g y) ≤ 1 * Real.exp c :=
              mul_le_mul hinv_le hexp_le (by positivity) (by norm_num)
          _ = Real.exp c := one_mul _
      have hterm2 : |r + c / g y - c| ≤ |r| + c + c := by
        calc |r + c / g y - c|
            ≤ |r + c / g y| + |c| := abs_sub _ _
          _ ≤ (|r| + |c / g y|) + |c| := by linarith [abs_add_le r (c / g y)]
          _ = |r| + c / g y + c := by
              rw [abs_of_nonneg (div_nonneg hc_nonneg (le_of_lt hgy_pos)), abs_of_nonneg hc_nonneg]
          _ ≤ |r| + c + c := by linarith
      rw [abs_mul]
      exact mul_le_mul hterm1 hterm2 (abs_nonneg _) (by positivity)
    have hsub : ∫ y in (0 : ℝ)..1,
        (1 / g y * Real.exp (c / g y) * (3 / 4 + c / g y - c) -
         1 / g y * Real.exp (c / g y) * (1 / 4 + c / g y - c)) = 0 := by
      rw [intervalIntegral.integral_sub (hint (3 / 4)) (hint (1 / 4)), h3, h1, sub_self]
    have hsimp : ∫ y in (0 : ℝ)..1, (1 / 2 : ℝ) * (1 / g y * Real.exp (c / g y)) = 0 := by
      conv_rhs => rw [← hsub]
      refine intervalIntegral.integral_congr fun y _ => ?_
      ring
    have hlow : (1 / (2 * g 1) : ℝ) ≤ ∫ y in (0 : ℝ)..1, (1 / 2 : ℝ) * (1 / g y * Real.exp (c / g y)) := by
      have hconst : ∫ _ in (0 : ℝ)..1, (1 / (2 * g 1) : ℝ) = 1 / (2 * g 1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        intervalIntegrable_const ?_ fun y hy => ?_
      · have hdiv : AEStronglyMeasurable (fun y => 1 / g y) μ₁ :=
          aestronglyMeasurable_const.div₀ hg_aem
        have hexp : AEStronglyMeasurable (fun y => Real.exp (c / g y)) μ₁ :=
          Real.continuous_exp.comp_aestronglyMeasurable (aestronglyMeasurable_const.div₀ hg_aem)
        refine int_of_bound_1 _ (Real.exp c) (aestronglyMeasurable_const.mul (hdiv.mul hexp))
          fun y hy => ?_
        have hgy1 : 1 ≤ g y := hg_ge y hy
        have hgy_pos : 0 < g y := hg_pos y hy
        have hinv_le : 1 / g y ≤ 1 := by rw [div_le_one hgy_pos]; exact hgy1
        have hexp_le : Real.exp (c / g y) ≤ Real.exp c :=
          Real.exp_le_exp.mpr (div_le_self hc_nonneg hgy1)
        rw [abs_of_nonneg (by positivity)]
        have hmul : 1 / g y * Real.exp (c / g y) ≤ 1 * Real.exp c :=
          mul_le_mul hinv_le hexp_le (by positivity) zero_le_one
        linarith [Real.exp_pos c]
      · have hgy_pos : 0 < g y := hg_pos y hy
        have hgy_le : g y ≤ g 1 := hg_le y hy
        have hinv_ge : 1 / g 1 ≤ 1 / g y := one_div_le_one_div_of_le hgy_pos hgy_le
        have hexp_ge : 1 ≤ Real.exp (c / g y) :=
          Real.one_le_exp (div_nonneg hc_nonneg (le_of_lt hgy_pos))
        have hmul : 1 / g 1 * 1 ≤ 1 / g y * Real.exp (c / g y) :=
          mul_le_mul hinv_ge hexp_ge (by norm_num) (by positivity)
        have : 1 / (2 * g 1) = (1 / 2 : ℝ) * (1 / g 1 * 1) := by ring
        linarith
    have hpos : (0 : ℝ) < 1 / (2 * g 1) := by positivity
    linarith
  -- Step 2: Set up kernel K(x, y) and apply Fubini to I₁ - I₂ = T₁ + T₂ = 0.
  let K : ℝ → ℝ → ℝ := fun x y => f x / g y * Real.exp (f x / g y)
  let F₁ : ℝ → ℝ → ℝ := fun x y => K x y * (x + f x / g y - f x)
  let F₂ : ℝ → ℝ → ℝ := fun x y => K x y * (y + f x / g y - f x)
  let G₁ : ℝ → ℝ → ℝ := fun x y => K x y * (x - 1 / 2)
  let G₂ : ℝ → ℝ → ℝ := fun x y => K x y * (1 / 2 - y)
  have hf_fst : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1) μ₂ :=
    hf_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hg_snd : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.2) μ₂ :=
    hg_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hdiv2 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1 / g p.2) μ₂ := hf_fst.div₀ hg_snd
  have hK_aem : AEStronglyMeasurable (Function.uncurry K) μ₂ :=
    hdiv2.mul (Real.continuous_exp.comp_aestronglyMeasurable hdiv2)
  have hK_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ K x y ∧ K x y ≤ f 1 * Real.exp (f 1) := by
    intro x hx y hy
    have hfx0 : 0 ≤ f x := hf_nonneg x hx
    have hfx1 : f x ≤ f 1 := hf_le x hx
    have hgy1 : 1 ≤ g y := hg_ge y hy
    have hgy0 : 0 < g y := hg_pos y hy
    have hq_nonneg : 0 ≤ f x / g y := div_nonneg hfx0 (le_of_lt hgy0)
    have hq_le : f x / g y ≤ f 1 := le_trans (div_le_self hfx0 hgy1) hfx1
    refine ⟨by positivity, ?_⟩
    exact mul_le_mul hq_le (Real.exp_le_exp.mpr hq_le) (by positivity) hf1_nonneg
  have hF₁_int : Integrable (Function.uncurry F₁) μ₂ := by
    have hae : AEStronglyMeasurable (Function.uncurry F₁) μ₂ :=
      hK_aem.mul (((continuous_fst.aestronglyMeasurable.add hdiv2)).sub hf_fst)
    refine int_of_bound_2 _ (f 1 * Real.exp (f 1) * (1 + f 1 + f 1)) hae fun p hp1 hp2 => ?_
    have hKb := hK_bound p.1 hp1 p.2 hp2
    have hfx0 : 0 ≤ f p.1 := hf_nonneg p.1 hp1
    have hfx1 : f p.1 ≤ f 1 := hf_le p.1 hp1
    have hq0 : 0 ≤ f p.1 / g p.2 := div_nonneg hfx0 (le_of_lt (hg_pos p.2 hp2))
    have hq1 : f p.1 / g p.2 ≤ f 1 := le_trans (div_le_self hfx0 (hg_ge p.2 hp2)) hfx1
    have hfac : |p.1 + f p.1 / g p.2 - f p.1| ≤ 1 + f 1 + f 1 := by
      rw [abs_le]
      constructor <;> linarith [hp1.1, hp1.2]
    change |K p.1 p.2 * (p.1 + f p.1 / g p.2 - f p.1)| ≤ _
    rw [abs_mul, abs_of_nonneg hKb.1]
    exact mul_le_mul hKb.2 hfac (abs_nonneg _) (by positivity)
  have hF₂_int : Integrable (Function.uncurry F₂) μ₂ := by
    have hae : AEStronglyMeasurable (Function.uncurry F₂) μ₂ :=
      hK_aem.mul (((continuous_snd.aestronglyMeasurable.add hdiv2)).sub hf_fst)
    refine int_of_bound_2 _ (f 1 * Real.exp (f 1) * (1 + f 1 + f 1)) hae fun p hp1 hp2 => ?_
    have hKb := hK_bound p.1 hp1 p.2 hp2
    have hfx0 : 0 ≤ f p.1 := hf_nonneg p.1 hp1
    have hfx1 : f p.1 ≤ f 1 := hf_le p.1 hp1
    have hq0 : 0 ≤ f p.1 / g p.2 := div_nonneg hfx0 (le_of_lt (hg_pos p.2 hp2))
    have hq1 : f p.1 / g p.2 ≤ f 1 := le_trans (div_le_self hfx0 (hg_ge p.2 hp2)) hfx1
    have hfac : |p.2 + f p.1 / g p.2 - f p.1| ≤ 1 + f 1 + f 1 := by
      rw [abs_le]
      constructor <;> linarith [hp2.1, hp2.2]
    change |K p.1 p.2 * (p.2 + f p.1 / g p.2 - f p.1)| ≤ _
    rw [abs_mul, abs_of_nonneg hKb.1]
    exact mul_le_mul hKb.2 hfac (abs_nonneg _) (by positivity)
  have hG₁_int : Integrable (Function.uncurry G₁) μ₂ := by
    have hae : AEStronglyMeasurable (Function.uncurry G₁) μ₂ :=
      hK_aem.mul (continuous_fst.aestronglyMeasurable.sub aestronglyMeasurable_const)
    refine int_of_bound_2 _ (f 1 * Real.exp (f 1)) hae fun p hp1 hp2 => ?_
    have hKb := hK_bound p.1 hp1 p.2 hp2
    have hfac : |p.1 - 1 / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hp1.1, hp1.2]
    change |K p.1 p.2 * (p.1 - 1 / 2)| ≤ _
    rw [abs_mul, abs_of_nonneg hKb.1]
    calc K p.1 p.2 * |p.1 - 1 / 2| ≤ (f 1 * Real.exp (f 1)) * 1 :=
          mul_le_mul hKb.2 hfac (abs_nonneg _) (by positivity)
      _ = f 1 * Real.exp (f 1) := mul_one _
  have hG₂_int : Integrable (Function.uncurry G₂) μ₂ := by
    have hae : AEStronglyMeasurable (Function.uncurry G₂) μ₂ :=
      hK_aem.mul (aestronglyMeasurable_const.sub continuous_snd.aestronglyMeasurable)
    refine int_of_bound_2 _ (f 1 * Real.exp (f 1)) hae fun p hp1 hp2 => ?_
    have hKb := hK_bound p.1 hp1 p.2 hp2
    have hfac : |1 / 2 - p.2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hp2.1, hp2.2]
    change |K p.1 p.2 * (1 / 2 - p.2)| ≤ _
    rw [abs_mul, abs_of_nonneg hKb.1]
    calc K p.1 p.2 * |1 / 2 - p.2| ≤ (f 1 * Real.exp (f 1)) * 1 :=
          mul_le_mul hKb.2 hfac (abs_nonneg _) (by positivity)
      _ = f 1 * Real.exp (f 1) := mul_one _
  have hI₁ : ∫ p, Function.uncurry F₁ p ∂μ₂ = 0 := by
    rw [integral_prod _ hF₁_int]
    have hae0 : (fun x => ∫ y, F₁ x y ∂μ₁) =ᵐ[μ₁] fun _ => (0 : ℝ) := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
      have hx' : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hx
      change ∫ y in Set.Ioc (0 : ℝ) 1, F₁ x y = 0
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hcongr : ∫ y in (0 : ℝ)..1, F₁ x y =
          ∫ y in (0 : ℝ)..1, f x * (1 / g y * Real.exp (f x / g y) * (x + f x / g y - f x)) := by
        refine intervalIntegral.integral_congr fun y _ => ?_
        dsimp [F₁, K]
        ring
      rw [hcongr, intervalIntegral.integral_const_mul, heq1 x hx', mul_zero]
    dsimp only [Function.uncurry]
    rw [integral_congr_ae hae0, integral_zero]
  have hI₂ : ∫ p, Function.uncurry F₂ p ∂μ₂ = 0 := by
    rw [integral_prod_symm _ hF₂_int]
    have hae0 : (fun y => ∫ x, F₂ x y ∂μ₁) =ᵐ[μ₁] fun _ => (0 : ℝ) := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun y hy => ?_
      have hy' : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hy
      have hgy_ne : g y ≠ 0 := ne_of_gt (hg_pos y hy')
      change ∫ x in Set.Ioc (0 : ℝ) 1, F₂ x y = 0
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hcongr : ∫ x in (0 : ℝ)..1, F₂ x y =
          ∫ x in (0 : ℝ)..1, g y * (f x / g y ^ 2 * Real.exp (f x / g y) * (y + f x / g y - f x)) := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        dsimp [F₂, K]
        field_simp [hgy_ne]
      rw [hcongr, intervalIntegral.integral_const_mul, heq2 y hy', mul_zero]
    dsimp only [Function.uncurry]
    rw [integral_congr_ae hae0, integral_zero]
  have hsum_zero : ∫ p, Function.uncurry G₁ p ∂μ₂ + ∫ p, Function.uncurry G₂ p ∂μ₂ = 0 := by
    rw [← integral_add hG₁_int hG₂_int]
    have heq : (fun p => Function.uncurry G₁ p + Function.uncurry G₂ p) =
        fun p => Function.uncurry F₁ p - Function.uncurry F₂ p := by
      ext ⟨x, y⟩
      dsimp [G₁, G₂, F₁, F₂]
      ring
    rw [heq, integral_sub hF₁_int hF₂_int, hI₁, hI₂, sub_self]
  -- Step 3: Nonnegativity of ∫ G₂ using antitonicity of y ↦ K x y.
  have hG₂_nonneg : 0 ≤ ∫ p, Function.uncurry G₂ p ∂μ₂ := by
    rw [integral_prod _ hG₂_int]
    refine integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_)
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hx
    change 0 ≤ ∫ y in Set.Ioc (0 : ℝ) 1, G₂ x y
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hKx_int : IntervalIntegrable (fun y => K x y) volume 0 1 := by
      have hd : AEStronglyMeasurable (fun y => f x / g y) μ₁ :=
        aestronglyMeasurable_const.div₀ hg_aem
      have hae : AEStronglyMeasurable (fun y => K x y) μ₁ :=
        hd.mul (Real.continuous_exp.comp_aestronglyMeasurable hd)
      refine int_of_bound_1 _ (f 1 * Real.exp (f 1)) hae fun y hy => ?_
      have hKb := hK_bound x hx' y hy
      rw [abs_of_nonneg hKb.1]
      exact hKb.2
    have hKx_anti : AntitoneOn (fun y => K x y) (Set.Icc 0 1) := by
      intro y₁ hy₁ y₂ hy₂ hle
      have hq_le : f x / g y₂ ≤ f x / g y₁ :=
        div_le_div_of_nonneg_left (hf_nonneg x hx') (hg_pos y₁ hy₁) (hg_mono hy₁ hy₂ hle)
      exact mul_le_mul hq_le (Real.exp_le_exp.mpr hq_le) (by positivity)
        (div_nonneg (hf_nonneg x hx') (le_of_lt (hg_pos y₁ hy₁)))
    have hsym := two_mul_integral_mul_sub_half (fun y => K x y) hKx_int
    have hle0 : ∫ y in (0 : ℝ)..1, (K x y - K x (1 - y)) * (y - 1 / 2) ≤ 0 := by
      have h0 : ∫ _ in (0 : ℝ)..1, (0 : ℝ) = 0 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero]
      conv_rhs => rw [← h0]
      refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (intervalIntegrable_symm_diff _ hKx_int) intervalIntegrable_const fun y hy => ?_
      have h1y : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      by_cases hyhalf : y ≤ 1 / 2
      · have hKge : K x (1 - y) ≤ K x y := hKx_anti hy h1y (by linarith)
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hKge) (by linarith)
      · have hKle : K x y ≤ K x (1 - y) := hKx_anti h1y hy (by linarith)
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hKle) (by linarith)
    have hneg : ∫ y in (0 : ℝ)..1, G₂ x y = - ∫ y in (0 : ℝ)..1, K x y * (y - 1 / 2) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ => ?_
      dsimp [G₂]
      ring
    linarith
  -- Step 4: Strict positivity of ∫ G₁ using monotonicity of x ↦ K x y and f(1/4) < f(3/4).
  let δ : ℝ := (f (3 / 4) - f (1 / 4)) / (32 * g 1)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hf_strict) (by positivity)
  have hG₁_ge : δ ≤ ∫ p, Function.uncurry G₁ p ∂μ₂ := by
    rw [integral_prod_symm _ hG₁_int]
    have hconst_eq : ∫ _ : ℝ, δ ∂μ₁ = δ := by
      rw [integral_const, hμ₁_real, one_smul]
    rw [← hconst_eq]
    refine integral_mono_ae (integrable_const δ) hG₁_int.integral_prod_right
      ((ae_restrict_mem measurableSet_Ioc).mono fun y hy => ?_)
    have hy' : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hy
    have hgy_pos : 0 < g y := hg_pos y hy'
    have hgy_le : g y ≤ g 1 := hg_le y hy'
    change δ ≤ ∫ x in Set.Ioc (0 : ℝ) 1, G₁ x y
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hKy_int : IntervalIntegrable (fun x => K x y) volume 0 1 := by
      have hd : AEStronglyMeasurable (fun x => f x / g y) μ₁ :=
        hf_aem.div₀ aestronglyMeasurable_const
      have hae : AEStronglyMeasurable (fun x => K x y) μ₁ :=
        hd.mul (Real.continuous_exp.comp_aestronglyMeasurable hd)
      refine int_of_bound_1 _ (f 1 * Real.exp (f 1)) hae fun x hx => ?_
      have hKb := hK_bound x hx y hy'
      rw [abs_of_nonneg hKb.1]
      exact hKb.2
    have hKy_mono : MonotoneOn (fun x => K x y) (Set.Icc 0 1) := by
      intro x₁ hx₁ x₂ hx₂ hle
      have hq_le : f x₁ / g y ≤ f x₂ / g y :=
        div_le_div_of_nonneg_right (hf_mono hx₁ hx₂ hle) (le_of_lt hgy_pos)
      exact mul_le_mul hq_le (Real.exp_le_exp.mpr hq_le) (by positivity)
        (div_nonneg (hf_nonneg x₂ hx₂) (le_of_lt hgy_pos))
    have hsym := two_mul_integral_mul_sub_half (fun x => K x y) hKy_int
    have hdiff_int := intervalIntegrable_symm_diff (fun x => K x y) hKy_int
    have hint_left : IntervalIntegrable (fun x => (K x y - K (1 - x) y) * (x - 1 / 2)) volume 0 (3 / 4) :=
      hdiff_int.mono_set (by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc le_rfl (by norm_num))
    have hint_right : IntervalIntegrable (fun x => (K x y - K (1 - x) y) * (x - 1 / 2)) volume (3 / 4) 1 :=
      hdiff_int.mono_set (by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc (by norm_num) le_rfl)
    have hsplit : ∫ x in (0 : ℝ)..1, (K x y - K (1 - x) y) * (x - 1 / 2) =
        (∫ x in (0 : ℝ)..(3 / 4), (K x y - K (1 - x) y) * (x - 1 / 2)) +
        ∫ x in (3 / 4 : ℝ)..1, (K x y - K (1 - x) y) * (x - 1 / 2) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_left hint_right).symm
    have hleft_nonneg : 0 ≤ ∫ x in (0 : ℝ)..(3 / 4), (K x y - K (1 - x) y) * (x - 1 / 2) := by
      have h0 : ∫ _ in (0 : ℝ)..(3 / 4), (0 : ℝ) = 0 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero]
      conv_lhs => rw [← h0]
      refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 3 / 4)
        intervalIntegrable_const hint_left fun x hx => ?_
      have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
      have h1x : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      by_cases hxhalf : x ≤ 1 / 2
      · have hKle : K x y ≤ K (1 - x) y := hKy_mono hx01 h1x (by linarith)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hKle) (by linarith)
      · have hKge : K (1 - x) y ≤ K x y := hKy_mono h1x hx01 (by linarith)
        exact mul_nonneg (sub_nonneg.mpr hKge) (by linarith)
    have hright_ge : 2 * δ ≤ ∫ x in (3 / 4 : ℝ)..1, (K x y - K (1 - x) y) * (x - 1 / 2) := by
      have hc : ∫ _ in (3 / 4 : ℝ)..1, ((f (3 / 4) - f (1 / 4)) / (4 * g 1)) = 2 * δ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        dsimp [δ]
        ring
      rw [← hc]
      refine intervalIntegral.integral_mono_on (by norm_num : (3 / 4 : ℝ) ≤ 1)
        intervalIntegrable_const hint_right fun x hx => ?_
      have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      have h1x : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hK_hi : K (3 / 4) y ≤ K x y := hKy_mono h34_mem hx01 hx.1
      have hK_lo : K (1 - x) y ≤ K (1 / 4) y := hKy_mono h1x h14_mem (by linarith [hx.1])
      have hexp1 : 1 ≤ Real.exp (f (1 / 4) / g y) :=
        Real.one_le_exp (div_nonneg (hf_nonneg (1 / 4) h14_mem) (le_of_lt hgy_pos))
      have hexp_le : Real.exp (f (1 / 4) / g y) ≤ Real.exp (f (3 / 4) / g y) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_of_lt hf_strict) (le_of_lt hgy_pos))
      have hKgap : (f (3 / 4) - f (1 / 4)) / g 1 ≤ K (3 / 4) y - K (1 / 4) y := by
        have hstep1 : (f (3 / 4) - f (1 / 4)) / g 1 ≤ (f (3 / 4) - f (1 / 4)) / g y :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr (le_of_lt hf_strict)) hgy_pos hgy_le
        have hstep2 : (f (3 / 4) - f (1 / 4)) / g y ≤ K (3 / 4) y - K (1 / 4) y := by
          dsimp [K]
          have h1 : f (1 / 4) / g y * Real.exp (f (1 / 4) / g y) ≤
              f (3 / 4) / g y * Real.exp (f (3 / 4) / g y) - (f (3 / 4) - f (1 / 4)) / g y := by
            have ha : 0 ≤ f (3 / 4) / g y := div_nonneg (hf_nonneg (3 / 4) h34_mem) (le_of_lt hgy_pos)
            have hb : (f (3 / 4) - f (1 / 4)) / g y = f (3 / 4) / g y - f (1 / 4) / g y :=
              sub_div _ _ _
            rw [hb]
            nlinarith [div_nonneg (sub_nonneg.mpr (le_of_lt hf_strict)) (le_of_lt hgy_pos)]
          linarith
        exact le_trans hstep1 hstep2
      have hgap_x : (f (3 / 4) - f (1 / 4)) / g 1 ≤ K x y - K (1 - x) y := by linarith
      have hpos_gap : 0 ≤ (f (3 / 4) - f (1 / 4)) / g 1 :=
        div_nonneg (sub_nonneg.mpr (le_of_lt hf_strict)) (le_of_lt hg1_pos)
      have hmul : (f (3 / 4) - f (1 / 4)) / g 1 * (1 / 4) ≤ (K x y - K (1 - x) y) * (x - 1 / 2) :=
        mul_le_mul hgap_x (by linarith [hx.1]) (by norm_num) (le_trans hpos_gap hgap_x)
      have heq_lhs : (f (3 / 4) - f (1 / 4)) / (4 * g 1) = (f (3 / 4) - f (1 / 4)) / g 1 * (1 / 4) := by
        ring
      linarith
    have : 2 * δ ≤ 2 * ∫ x in (0 : ℝ)..1, G₁ x y := by
      dsimp [G₁]
      linarith
    linarith
  linarith
