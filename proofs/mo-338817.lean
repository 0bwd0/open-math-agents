import OMAStatements.S_mo_338817

open OMA.S_mo_338817 MeasureTheory Set

private lemma weight_pos (a p y : ℝ) : 0 < weight a p y := by
  unfold weight
  have h1 : 0 < 1 + y ^ 2 := by positivity
  exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h1 _)

private lemma weight_le_exp {a p : ℝ} (hp : 0 < p) (y : ℝ) :
    weight a p y ≤ Real.exp (-a * y ^ 2) := by
  unfold weight
  have h1 : (1 : ℝ) ≤ 1 + y ^ 2 := by nlinarith
  have hrpow : (1 + y ^ 2) ^ (-p) ≤ 1 := by
    calc (1 + y ^ 2) ^ (-p) ≤ (1 : ℝ) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one h1 (by linarith)
      _ = 1 := Real.one_rpow _
  have := mul_le_mul_of_nonneg_left hrpow (le_of_lt (Real.exp_pos (-a * y ^ 2)))
  simpa using this

private lemma weight_continuous (a p : ℝ) : Continuous (weight a p) := by
  unfold weight
  have h1 : Continuous (fun y : ℝ => Real.exp (-a * y ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))
  have h2 : Continuous (fun y : ℝ => (1 + y ^ 2) ^ (-p)) :=
    (continuous_const.add (continuous_id.pow 2)).rpow_const
      (fun y => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + y ^ 2)))
  exact h1.mul h2

private lemma integrable_abs_pow_weight_exp {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (C : ℝ) (r : ℕ) :
    Integrable (fun y : ℝ => |y| ^ r * weight a p y * Real.exp (C * |y|)) := by
  set M : ℝ := Real.exp (((r : ℝ) + |C|) ^ 2 / (2 * a))
  have hdom : Integrable (fun y : ℝ => M * Real.exp (-(a / 2) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).const_mul M
  have hcont : Continuous (fun y : ℝ => |y| ^ r * weight a p y * Real.exp (C * |y|)) :=
    ((continuous_abs.pow r).mul (weight_continuous a p)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have hnn : 0 ≤ |y| ^ r * weight a p y * Real.exp (C * |y|) :=
    mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg y) r) (le_of_lt (weight_pos a p y)))
      (le_of_lt (Real.exp_pos _))
  rw [Real.norm_of_nonneg hnn]
  have hpow : |y| ^ r ≤ Real.exp ((r : ℝ) * |y|) := by
    have hle : |y| ≤ Real.exp |y| := by linarith [Real.add_one_le_exp |y|]
    calc |y| ^ r ≤ (Real.exp |y|) ^ r := pow_le_pow_left₀ (abs_nonneg y) hle r
      _ = Real.exp ((r : ℝ) * |y|) := by rw [← Real.exp_nat_mul]
  have hwt : weight a p y ≤ Real.exp (-a * y ^ 2) := weight_le_exp hp y
  have hexpC : Real.exp (C * |y|) ≤ Real.exp (|C| * |y|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg y))
  have hprod : |y| ^ r * weight a p y * Real.exp (C * |y|) ≤
      Real.exp ((r : ℝ) * |y| + (-a * y ^ 2) + |C| * |y|) := by
    have h1 := mul_le_mul hpow hwt (le_of_lt (weight_pos a p y)) (le_of_lt (Real.exp_pos _))
    have h2 := mul_le_mul h1 hexpC (le_of_lt (Real.exp_pos _))
      (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
    simpa [Real.exp_add, mul_assoc] using h2
  have hsq : (r : ℝ) * |y| + (-a * y ^ 2) + |C| * |y| ≤
      ((r : ℝ) + |C|) ^ 2 / (2 * a) + (-(a / 2) * y ^ 2) := by
    have hsq0 : 0 ≤ (a / 2) * (|y| - ((r : ℝ) + |C|) / a) ^ 2 := by positivity
    have habs : |y| ^ 2 = y ^ 2 := sq_abs y
    have hident : (a / 2) * (|y| - ((r : ℝ) + |C|) / a) ^ 2 =
        ((r : ℝ) + |C|) ^ 2 / (2 * a) + (-(a / 2) * y ^ 2) -
          ((r : ℝ) * |y| + (-a * y ^ 2) + |C| * |y|) := by
      rw [← habs]
      field_simp [ne_of_gt ha]
      ring
    linarith
  calc |y| ^ r * weight a p y * Real.exp (C * |y|)
      ≤ Real.exp ((r : ℝ) * |y| + (-a * y ^ 2) + |C| * |y|) := hprod
    _ ≤ Real.exp (((r : ℝ) + |C|) ^ 2 / (2 * a) + (-(a / 2) * y ^ 2)) :=
        Real.exp_le_exp.mpr hsq
    _ = M * Real.exp (-(a / 2) * y ^ 2) := by rw [Real.exp_add]

private lemma integrable_pow_weight {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (k : ℕ) :
    Integrable (fun y : ℝ => y ^ k * weight a p y) := by
  have hdom := integrable_abs_pow_weight_exp ha hp 0 k
  have hcont : Continuous (fun y : ℝ => y ^ k * weight a p y) :=
    (continuous_id.pow k).mul (weight_continuous a p)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (le_of_lt (weight_pos a p y))]
  simp

private lemma coefficient_eq_integral {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (k : ℕ) :
    coefficient a p k = ∫ y : ℝ, y ^ k * weight a p y := by
  let f : ℝ → ℝ := fun y => y ^ k * weight a p y
  have hint : Integrable f := integrable_pow_weight ha hp k
  have hsplit : (∫ y in Iic (0 : ℝ), f y) + (∫ y in Ioi (0 : ℝ), f y) = ∫ y : ℝ, f y := by
    have hc : (Iic (0 : ℝ))ᶜ = Ioi (0 : ℝ) := Set.compl_Iic
    rw [← hc]
    exact MeasureTheory.integral_add_compl measurableSet_Iic hint
  have hIic_Iio : ∫ y in Iic (0 : ℝ), f y = ∫ y in Iio (0 : ℝ), f y :=
    MeasureTheory.setIntegral_congr_set Iio_ae_eq_Iic.symm
  have hneg : ∫ y in Iio (0 : ℝ), f y = ∫ y in Ioi (0 : ℝ), f (-y) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding ((Set.Iio (0 : ℝ)).indicator f)
    rw [← hcomp]
    congr 1
    ext y
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · have hy' : -y ∈ Iio (0 : ℝ) := by simp [Set.mem_Ioi, Set.mem_Iio] at hy ⊢; linarith
      simp [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
    · have hy' : -y ∉ Iio (0 : ℝ) := by simp [Set.mem_Ioi, Set.mem_Iio] at hy ⊢; linarith
      simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  have hf_neg : ∀ y : ℝ, f (-y) = (-1 : ℝ) ^ k * f y := by
    intro y
    dsimp only [f, weight]
    rw [neg_pow, neg_sq]
    ring
  have hIio : ∫ y in Iio (0 : ℝ), f y = (-1 : ℝ) ^ k * ∫ y in Ioi (0 : ℝ), f y := by
    rw [hneg]
    simp_rw [hf_neg]
    exact MeasureTheory.integral_const_mul _ _
  have htot : ∫ y : ℝ, f y = (1 + (-1 : ℝ) ^ k) * ∫ y in Ioi (0 : ℝ), f y := by
    rw [← hsplit, hIic_Iio, hIio]
    ring
  have hU : scaledU (((k : ℝ) + 1) / 2) ((((k : ℝ) + 1) / 2) + 1 - p) a =
      2 * ∫ y in Ioi (0 : ℝ), f y := by
    unfold scaledU
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    have h1 : 2 * (((k : ℝ) + 1) / 2) - 1 = (k : ℝ) := by ring
    have h2 : (((k : ℝ) + 1) / 2) + 1 - p - (((k : ℝ) + 1) / 2) - 1 = -p := by ring
    rw [h1, h2, Real.rpow_natCast]
    dsimp only [f, weight]
    ring
  unfold coefficient
  dsimp only
  rw [hU, htot]
  ring

private lemma summable_and_tsum_terms {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (b : ℝ) (r : ℕ) :
    Summable (terms a p b r) ∧
      ∑' n, terms a p b r n = ∫ y : ℝ, y ^ r * weight a p y * Real.exp (b * y) := by
  let g : ℕ → ℝ → ℝ := fun n y => y ^ r * weight a p y * ((b * y) ^ n / (n.factorial : ℝ))
  have hg_int : ∀ n, Integrable (g n) := by
    intro n
    have h := (integrable_pow_weight ha hp (r + n)).const_mul (b ^ n / (n.factorial : ℝ))
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [g]
    rw [pow_add, mul_pow]
    ring
  have hg_eq : ∀ n, ∫ y : ℝ, g n y = terms a p b r n := by
    intro n
    unfold terms
    rw [coefficient_eq_integral ha hp (r + n), ← MeasureTheory.integral_const_mul]
    congr 1
    ext y
    dsimp only [g]
    rw [pow_add, mul_pow]
    ring
  have hlint_eq : ∀ y : ℝ, (∑' n : ℕ, (‖g n y‖ₑ : ENNReal)) =
      ENNReal.ofReal (|y| ^ r * weight a p y * Real.exp (|b| * |y|)) := by
    intro y
    have hnorm : ∀ n, ‖g n y‖ = |y| ^ r * weight a p y * ((|b| * |y|) ^ n / (n.factorial : ℝ)) := by
      intro n
      dsimp only [g]
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_mul,
        Real.norm_eq_abs y, Real.norm_eq_abs b,
        Real.norm_of_nonneg (le_of_lt (weight_pos a p y)),
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hnn : ∀ n, 0 ≤ ‖g n y‖ := fun n => norm_nonneg _
    have hhas : HasSum (fun n : ℕ => ‖g n y‖) (|y| ^ r * weight a p y * Real.exp (|b| * |y|)) := by
      simp_rw [hnorm]
      have hexp := NormedSpace.expSeries_div_hasSum_exp (|b| * |y|)
      rw [← Real.exp_eq_exp_ℝ] at hexp
      exact hexp.mul_left (|y| ^ r * weight a p y)
    have heq : (fun n : ℕ => (‖g n y‖ₑ : ENNReal)) = (fun n : ℕ => ENNReal.ofReal ‖g n y‖) := by
      ext n
      rw [← ofReal_norm]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg hnn hhas.summable, hhas.tsum_eq]
  have hsum_lint_lt : (∑' n : ℕ, ∫⁻ y : ℝ, ‖g n y‖ₑ) ≠ ⊤ := by
    rw [← MeasureTheory.lintegral_tsum (fun n => (hg_int n).aestronglyMeasurable.enorm)]
    simp_rw [hlint_eq]
    have hint_dom := integrable_abs_pow_weight_exp ha hp |b| r
    have hfin := hint_dom.2
    unfold HasFiniteIntegral at hfin
    have heq : (fun y : ℝ => ENNReal.ofReal (|y| ^ r * weight a p y * Real.exp (|b| * |y|))) =
        (fun y : ℝ => ‖|y| ^ r * weight a p y * Real.exp (|b| * |y|)‖ₑ) := by
      ext y
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity [weight_pos a p y])]
    rw [heq]
    exact ne_of_lt hfin
  have htsum_eq : ∫ y : ℝ, ∑' n, g n y = ∑' n, ∫ y : ℝ, g n y :=
    MeasureTheory.integral_tsum (fun n => (hg_int n).aestronglyMeasurable) hsum_lint_lt
  have hpointwise : ∀ y : ℝ, ∑' n : ℕ, g n y = y ^ r * weight a p y * Real.exp (b * y) := by
    intro y
    have hexp := NormedSpace.expSeries_div_hasSum_exp (b * y)
    rw [← Real.exp_eq_exp_ℝ] at hexp
    exact (hexp.mul_left (y ^ r * weight a p y)).tsum_eq
  have hsummable_norm : Summable (fun n : ℕ => ∫ y : ℝ, ‖g n y‖) := by
    have hnn : ∀ n, 0 ≤ ∫ y : ℝ, ‖g n y‖ := fun n => integral_nonneg (fun y => norm_nonneg _)
    set C : ENNReal := ∑' n : ℕ, ∫⁻ y : ℝ, ‖g n y‖ₑ
    refine summable_of_sum_le (c := C.toReal) hnn (fun s => ?_)
    have hle_e : ENNReal.ofReal (∑ n ∈ s, ∫ y : ℝ, ‖g n y‖) ≤ C := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => hnn n)]
      have heq : ∀ n, ENNReal.ofReal (∫ y : ℝ, ‖g n y‖) = ∫⁻ y : ℝ, ‖g n y‖ₑ :=
        fun n => MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm (hg_int n)
      simp_rw [heq]
      exact ENNReal.sum_le_tsum s
    have hsum_nn : 0 ≤ ∑ n ∈ s, ∫ y : ℝ, ‖g n y‖ := Finset.sum_nonneg (fun n _ => hnn n)
    rw [← ENNReal.toReal_ofReal hsum_nn]
    exact ENNReal.toReal_mono hsum_lint_lt hle_e
  have hsummable : Summable (terms a p b r) := by
    refine Summable.of_norm_bounded hsummable_norm (fun n => ?_)
    rw [← hg_eq n]
    exact MeasureTheory.norm_integral_le_integral_norm _
  refine ⟨hsummable, ?_⟩
  simp_rw [← hg_eq, ← htsum_eq, hpointwise]

theorem OMA.solution : type_of% @OMA.S_mo_338817.main := by
  intro x m τ σ ν hτ hσ hν
  dsimp only
  set s := Real.sqrt ν * σ
  set a := s ^ 2 / (2 * τ ^ 2)
  set p := (ν + 1) / 2
  set b := s * (m - x) / τ ^ 2
  have hs : 0 < s := mul_pos (Real.sqrt_pos.mpr hν) hσ
  have ha : 0 < a := by positivity
  have hp : 0 < p := by positivity
  obtain ⟨hsum0, htsum0⟩ := summable_and_tsum_terms ha hp b 0
  obtain ⟨hsum1, htsum1⟩ := summable_and_tsum_terms ha hp b 1
  simp only [pow_zero, one_mul] at htsum0
  simp only [pow_one] at htsum1
  have hpost_int : Integrable (fun y : ℝ => weight a p y * Real.exp (b * y)) := by
    have hdom := integrable_abs_pow_weight_exp ha hp |b| 0
    have hcont : Continuous (fun y : ℝ => weight a p y * Real.exp (b * y)) :=
      (weight_continuous a p).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (weight_pos a p y)) (le_of_lt (Real.exp_pos _)))]
    simp only [pow_zero, one_mul]
    have hle : b * y ≤ |b| * |y| := by
      calc b * y ≤ |b * y| := le_abs_self _
        _ = |b| * |y| := abs_mul b y
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (le_of_lt (weight_pos a p y))
  have hpos : 0 < ∫ y : ℝ, weight a p y * Real.exp (b * y) := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun y => mul_nonneg (le_of_lt (weight_pos a p y)) (le_of_lt (Real.exp_pos _))) hpost_int]
    have hsupp : Function.support (fun y : ℝ => weight a p y * Real.exp (b * y)) = Set.univ := by
      ext y
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact ne_of_gt (mul_pos (weight_pos a p y) (Real.exp_pos _))
    rw [hsupp]
    simp
  refine ⟨hpos, hsum0, hsum1, ?_⟩
  rw [htsum0, htsum1]
  have h1 : (fun y : ℝ => y * (weight a p y * Real.exp (b * y))) =
      (fun y : ℝ => y * weight a p y * Real.exp (b * y)) := by
    ext y; ring
  rw [h1]
