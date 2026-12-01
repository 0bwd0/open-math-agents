import OMAStatements.S_mo_154245
import Mathlib

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_154245
open scoped Topology ProbabilityTheory

private lemma rowAvg_measurable {Ω : Type*} [MeasurableSpace Ω]
    {X : (n : ℕ) → Fin (n + 1) → Ω → ℝ}
    (hmeas : ∀ n j, Measurable (X n j)) (n : ℕ) :
    Measurable (rowAvg X n) :=
  (Finset.measurable_sum Finset.univ fun j _ => hmeas n j).div_const _

private lemma rowAvg_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : (n : ℕ) → Fin (n + 1) → Ω → ℝ}
    (hmem : ∀ n j, MemLp (X n j) 2 P) (n : ℕ) :
    MemLp (rowAvg X n) 2 P := by
  have hsum : MemLp (fun ω => ∑ j : Fin (n + 1), X n j ω) 2 P :=
    memLp_finsetSum Finset.univ (fun j _ => hmem n j)
  have h : rowAvg X n = fun ω => (n + 1 : ℝ)⁻¹ * (∑ j : Fin (n + 1), X n j ω) := by
    ext ω
    simp [rowAvg, div_eq_inv_mul]
  rw [h]
  exact hsum.const_mul _

private lemma rowAvg_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : (n : ℕ) → Fin (n + 1) → Ω → ℝ} {μ : ℝ}
    (hmem : ∀ n j, MemLp (X n j) 2 P)
    (hmean : ∀ n j, ∫ ω, X n j ω ∂P = μ) (n : ℕ) :
    ∫ ω, rowAvg X n ω ∂P = μ := by
  have hint : ∀ j : Fin (n + 1), Integrable (X n j) P :=
    fun j => (hmem n j).integrable one_le_two
  simp only [rowAvg, integral_div]
  rw [integral_finsetSum Finset.univ (fun j _ => hint j)]
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hpos]

private lemma rowAvg_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : (n : ℕ) → Fin (n + 1) → Ω → ℝ} {c : ℝ}
    (hmeas : ∀ n j, Measurable (X n j))
    (hmem : ∀ n j, MemLp (X n j) 2 P)
    (hindep : ∀ n, iIndepFun (X n) P)
    (hvar : ∀ n j, Var[X n j; P] = (n + 1 : ℝ) ^ c - 1) (n : ℕ) :
    Var[rowAvg X n; P] = ((n + 1 : ℝ) ^ c - 1) / (n + 1 : ℝ) := by
  have h : rowAvg X n = fun ω => (n + 1 : ℝ)⁻¹ * (∑ j : Fin (n + 1), X n j ω) := by
    ext ω
    simp [rowAvg, div_eq_inv_mul]
  rw [h, variance_const_mul, variance_fun_sum (fun j => hmem n j)]
  have hcov : ∀ j k : Fin (n + 1),
      cov[X n j, X n k; P] = if j = k then (n + 1 : ℝ) ^ c - 1 else 0 := by
    intro j k
    split_ifs with hjk
    · subst hjk
      rw [covariance_self (hmeas n j).aemeasurable, hvar n j]
    · exact ((hindep n).indepFun hjk).covariance_eq_zero (hmem n j) (hmem n k)
  simp only [hcov, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hpos]

private lemma variance_tendsto_zero {c : ℝ} (hc : c < 1) :
    Tendsto (fun n : ℕ => ((n + 1 : ℝ) ^ c - 1) / (n + 1 : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 - c))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hc)).comp h1
  have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h1
  have heq : (fun n : ℕ => ((n + 1 : ℝ) ^ c - 1) / (n + 1 : ℝ)) =
      fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 - c)) - ((n : ℝ) + 1)⁻¹ := by
    ext n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [sub_div, one_div]
    congr 1
    rw [show -(1 - c) = c - 1 by ring, Real.rpow_sub hpos, Real.rpow_one]
  rw [heq, show (0 : ℝ) = 0 - 0 by ring]
  exact h2.sub h3

private lemma tendsto_integral_bcf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : (n : ℕ) → Fin (n + 1) → Ω → ℝ} {μ c : ℝ}
    (hc : c < 1)
    (hmeas : ∀ n j, Measurable (X n j))
    (hmem : ∀ n j, MemLp (X n j) 2 P)
    (hindep : ∀ n, iIndepFun (X n) P)
    (hmean : ∀ n j, ∫ ω, X n j ω ∂P = μ)
    (hvar : ∀ n j, Var[X n j; P] = (n + 1 : ℝ) ^ c - 1)
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ x, f x ∂(rowAvgLaw P X hmeas n : Measure ℝ))
      atTop (𝓝 (∫ x, f x ∂(diracProba μ : Measure ℝ))) := by
  have hdirac : ∫ x, f x ∂(diracProba μ : Measure ℝ) = f μ := by
    change ∫ x, f x ∂(Measure.dirac μ) = f μ
    exact integral_dirac (fun x => f x) μ
  rw [hdirac, Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousAt f μ := f.continuous.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hδf⟩ := hcont (ε / 2) (half_pos hε)
  have hvar0 : Tendsto (fun n : ℕ => Var[rowAvg X n; P]) atTop (𝓝 0) := by
    have hfun : (fun n : ℕ => Var[rowAvg X n; P]) =
        fun n : ℕ => ((n + 1 : ℝ) ^ c - 1) / (n + 1 : ℝ) := by
      ext n
      exact rowAvg_variance hmeas hmem hindep hvar n
    rw [hfun]
    exact variance_tendsto_zero hc
  have hscaled : Tendsto (fun n : ℕ => (2 * ‖f‖) * (Var[rowAvg X n; P] / δ ^ 2))
      atTop (𝓝 0) := by
    have h := (hvar0.div_const (δ ^ 2)).const_mul (2 * ‖f‖)
    simpa using h
  rw [Metric.tendsto_atTop] at hscaled
  obtain ⟨N, hN⟩ := hscaled (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hS_meas : Measurable (rowAvg X n) := rowAvg_measurable hmeas n
  have hmap : ∫ x, f x ∂(rowAvgLaw P X hmeas n : Measure ℝ) =
      ∫ ω, f (rowAvg X n ω) ∂P := by
    change ∫ x, f x ∂(P.map (rowAvg X n)) = _
    exact integral_map hS_meas.aemeasurable f.continuous.aestronglyMeasurable
  rw [hmap, Real.dist_eq]
  have hf_int : Integrable (fun ω => f (rowAvg X n ω)) P :=
    (f.integrable (rowAvgLaw P X hmeas n : Measure ℝ)).comp_measurable hS_meas
  have hsub : ∫ ω, f (rowAvg X n ω) ∂P - f μ =
      ∫ ω, (f (rowAvg X n ω) - f μ) ∂P := by
    rw [integral_sub hf_int (integrable_const (f μ)), integral_const]
    simp
  rw [hsub]
  set A : Set Ω := {ω | δ ≤ |rowAvg X n ω - μ|}
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const ((hS_meas.sub measurable_const).abs)
  have hpt : ∀ ω, |f (rowAvg X n ω) - f μ| ≤
      ε / 2 + A.indicator (fun _ => 2 * ‖f‖) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      have h1 : |f (rowAvg X n ω) - f μ| ≤ ‖f (rowAvg X n ω)‖ + ‖f μ‖ := by
        simpa [Real.norm_eq_abs] using norm_sub_le (f (rowAvg X n ω)) (f μ)
      have h2 : ‖f (rowAvg X n ω)‖ ≤ ‖f‖ := f.norm_coe_le_norm _
      have h3 : ‖f μ‖ ≤ ‖f‖ := f.norm_coe_le_norm _
      linarith
    · rw [Set.indicator_of_notMem hω, add_zero]
      have hlt : dist (rowAvg X n ω) μ < δ := by
        rw [Real.dist_eq]
        exact lt_of_not_ge hω
      exact le_of_lt (by simpa [Real.dist_eq] using hδf hlt)
  have hnorm_le : |∫ ω, (f (rowAvg X n ω) - f μ) ∂P| ≤
      ∫ ω, |f (rowAvg X n ω) - f μ| ∂P := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun ω => f (rowAvg X n ω) - f μ)
  have hrhs_int : Integrable (fun ω => ε / 2 + A.indicator (fun _ => 2 * ‖f‖) ω) P :=
    (integrable_const (ε / 2)).add ((integrable_const (2 * ‖f‖)).indicator hA_meas)
  have hint_le : ∫ ω, |f (rowAvg X n ω) - f μ| ∂P ≤
      ∫ ω, (ε / 2 + A.indicator (fun _ => 2 * ‖f‖) ω) ∂P :=
    integral_mono ((hf_int.sub (integrable_const (f μ))).abs) hrhs_int hpt
  have hrhs_eval : ∫ ω, (ε / 2 + A.indicator (fun _ => 2 * ‖f‖) ω) ∂P =
      ε / 2 + P.real A * (2 * ‖f‖) := by
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hA_meas),
      integral_const, integral_indicator_const _ hA_meas]
    simp [smul_eq_mul]
  have hcheb : P A ≤ ENNReal.ofReal (Var[rowAvg X n; P] / δ ^ 2) := by
    have h := meas_ge_le_variance_div_sq (rowAvg_memLp hmem n) hδ
    rwa [rowAvg_mean hmem hmean n] at h
  have hPreal : P.real A ≤ Var[rowAvg X n; P] / δ ^ 2 := by
    have hvar_nn : 0 ≤ Var[rowAvg X n; P] / δ ^ 2 :=
      div_nonneg (variance_nonneg _ _) (sq_nonneg _)
    calc P.real A = (P A).toReal := rfl
      _ ≤ (ENNReal.ofReal (Var[rowAvg X n; P] / δ ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = Var[rowAvg X n; P] / δ ^ 2 := ENNReal.toReal_ofReal hvar_nn
  have hsmall : (2 * ‖f‖) * (Var[rowAvg X n; P] / δ ^ 2) < ε / 2 := by
    have h := hN n hn
    rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  have hmul_le : P.real A * (2 * ‖f‖) ≤ (2 * ‖f‖) * (Var[rowAvg X n; P] / δ ^ 2) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hPreal (by positivity)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_154245.main := by
  intro Ω _ P _ X μ c _ hc hmeas _ hmem hindep hmean hvar
  refine ⟨diracProba μ, ?_, ?_, ?_⟩
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    exact tendsto_integral_bcf hc hmeas hmem hindep hmean hvar f
  · change ∫ x, x ∂(Measure.dirac μ) = μ
    exact integral_dirac id μ
  · change (Measure.dirac μ).map (fun x => 2 * μ - x) = Measure.dirac μ
    rw [Measure.map_dirac]
    congr 1
    ring
