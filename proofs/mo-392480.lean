import OMAStatements.S_mo_392480
import Mathlib

open MeasureTheory

private lemma expectation_bound
    (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (ρ c : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hX_int : ∀ n, Integrable (X n) μ)
    (hdrift : ∀ n, μ[X (n + 1) | ℱ n] ≤ᵐ[μ] fun ω => ρ * X n ω + c) :
    ∀ k : ℕ, ∫ ω, X k ω ∂μ ≤ ρ ^ k * (∫ ω, X 0 ω ∂μ) + c * (1 - ρ ^ k) / (1 - ρ) := by
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have h1 : 1 - ρ ≠ 0 := by linarith
    have h_eq : ∫ ω, μ[X (k + 1) | ℱ k] ω ∂μ = ∫ ω, X (k + 1) ω ∂μ :=
      integral_condExp (ℱ.le k)
    have h_rhs_int : Integrable (fun ω => ρ * X k ω + c) μ :=
      ((hX_int k).const_mul ρ).add (integrable_const c)
    have h_mono : ∫ ω, μ[X (k + 1) | ℱ k] ω ∂μ ≤ ∫ ω, (ρ * X k ω + c) ∂μ :=
      integral_mono_ae integrable_condExp h_rhs_int (hdrift k)
    have h_rhs_eq : ∫ ω, (ρ * X k ω + c) ∂μ = ρ * (∫ ω, X k ω ∂μ) + c := by
      rw [integral_add ((hX_int k).const_mul ρ) (integrable_const c),
        integral_const_mul, integral_const, probReal_univ, one_smul]
    have h_step : ∫ ω, X (k + 1) ω ∂μ ≤ ρ * (∫ ω, X k ω ∂μ) + c := by
      linarith
    have h_alg :
        ρ * (ρ ^ k * (∫ ω, X 0 ω ∂μ) + c * (1 - ρ ^ k) / (1 - ρ)) + c =
          ρ ^ (k + 1) * (∫ ω, X 0 ω ∂μ) + c * (1 - ρ ^ (k + 1)) / (1 - ρ) := by
      field_simp [h1]
      ring
    nlinarith

private lemma tightness_witness
    (ρ c x₀ : ℝ) (k : ℕ) (M : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : 0 < c) (hx0 : 0 ≤ x₀) (hk : 1 ≤ k)
    (hM : ρ ^ k * x₀ + c * (1 - ρ ^ k) / (1 - ρ) ≤ M) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (μ : @Measure Ω m),
      letI : MeasurableSpace Ω := m
      IsProbabilityMeasure μ ∧
      ∃ (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ),
        Adapted ℱ X ∧
        (∀ n, Integrable (X n) μ) ∧
        (∀ n ω, 0 ≤ X n ω) ∧
        (∀ ω, X 0 ω = x₀) ∧
        (∀ n, μ[X (n + 1) | ℱ n] ≤ᵐ[μ] fun ω => ρ * X n ω + c) ∧
        ∫ ω in {ω | M ≤ X k ω}, X k ω ∂μ =
          ρ ^ k * x₀ + c * (1 - ρ ^ k) / (1 - ρ) := by
  let a : ℕ → ℝ := fun n => ρ ^ n * x₀ + c * (1 - ρ ^ n) / (1 - ρ)
  have h1pos : 0 < 1 - ρ := by linarith
  have h1ne : 1 - ρ ≠ 0 := ne_of_gt h1pos
  have ha0 : a 0 = x₀ := by simp [a]
  have ha_rec : ∀ n, a (n + 1) = ρ * a n + c := by
    intro n
    dsimp [a]
    field_simp [h1ne]
    ring
  have ha_nonneg : ∀ n, 0 ≤ a n := by
    intro n
    have hpow_le : ρ ^ n ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have hpow_nonneg : 0 ≤ ρ ^ n := pow_nonneg hρ0.le n
    dsimp [a]
    have hterm1 : 0 ≤ ρ ^ n * x₀ := mul_nonneg hpow_nonneg hx0
    have hterm2 : 0 ≤ c * (1 - ρ ^ n) / (1 - ρ) :=
      div_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hpow_le)) h1pos.le
    linarith
  have hak_pos : 0 < a k := by
    have hpow_lt : ρ ^ k < 1 := pow_lt_one₀ hρ0.le hρ1 (by omega)
    have hpow_nonneg : 0 ≤ ρ ^ k := pow_nonneg hρ0.le k
    dsimp [a]
    have hterm1 : 0 ≤ ρ ^ k * x₀ := mul_nonneg hpow_nonneg hx0
    have hterm2 : 0 < c * (1 - ρ ^ k) / (1 - ρ) :=
      div_pos (mul_pos hc (sub_pos.mpr hpow_lt)) h1pos
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le hak_pos hM
  let p : ℝ := a k / M
  have hp_pos : 0 < p := div_pos hak_pos hM_pos
  have hp_le : p ≤ 1 := (div_le_one hM_pos).mpr hM
  let μ : Measure Bool :=
    ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    simp [μ, ← ENNReal.ofReal_add hp_pos.le (sub_nonneg.mpr hp_le)]
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun n => if n < k then ⊥ else ⊤
      mono' := by
        intro i j hij
        dsimp
        split_ifs with hi hj
        · exact le_rfl
        · exact bot_le
        · omega
        · exact le_rfl
      le' := by
        intro n
        split_ifs
        · exact bot_le
        · exact le_rfl }
  let X : ℕ → Bool → ℝ := fun n ω =>
    if n < k then a n else if n = k then (if ω then M else 0) else 0
  have hX_int : ∀ n, Integrable (X n) μ := fun n => Integrable.of_finite
  have hX_nonneg : ∀ n ω, 0 ≤ X n ω := by
    intro n ω
    dsimp [X]
    split_ifs
    · exact ha_nonneg n
    · exact hM_pos.le
    · exact le_rfl
    · exact le_rfl
  have h_int_Xk : ∫ ω, X k ω ∂μ = a k := by
    have hXk_eq : X k = fun ω => if ω then M else 0 := by
      funext ω
      simp [X]
    rw [hXk_eq]
    have : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac true) := ⟨by simp⟩
    have : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac false) := ⟨by simp⟩
    have h_int1 : Integrable (fun ω : Bool => if ω then M else 0)
        (ENNReal.ofReal p • Measure.dirac true) := Integrable.of_finite
    have h_int2 : Integrable (fun ω : Bool => if ω then M else 0)
        (ENNReal.ofReal (1 - p) • Measure.dirac false) := Integrable.of_finite
    rw [show μ = ENNReal.ofReal p • Measure.dirac true +
        ENNReal.ofReal (1 - p) • Measure.dirac false from rfl]
    rw [integral_add_measure h_int1 h_int2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hp_le), p,
      div_mul_cancel₀ _ hM_pos.ne']
  refine ⟨Bool, inferInstance, μ, hμ_prob, ℱ, X, ?_, hX_int, hX_nonneg, ?_, ?_, ?_⟩
  · intro n
    by_cases hn : n < k
    · have hFn : ℱ n = ⊥ := by simp [ℱ, hn]
      have hXn : X n = fun _ => a n := by
        funext ω
        simp [X, hn]
      rw [hFn, hXn]
      exact measurable_const
    · have hFn : ℱ n = ⊤ := by simp [ℱ, hn]
      rw [hFn]
      exact fun _ _ => trivial
  · intro ω
    have h0k : 0 < k := by omega
    simp [X, h0k, ha0]
  · intro n
    by_cases hlt : n + 1 < k
    · have hnk : n < k := by omega
      have hXsucc : X (n + 1) = fun _ => a (n + 1) := by
        funext ω
        simp [X, hlt]
      have hXn : ∀ ω, X n ω = a n := fun ω => by simp [X, hnk]
      rw [hXsucc, condExp_const (ℱ.le n)]
      exact Filter.Eventually.of_forall (fun ω => by dsimp only; rw [hXn ω, ha_rec n])
    · by_cases heq : n + 1 = k
      · have hnk : n < k := by omega
        have hFn : ℱ n = ⊥ := by simp [ℱ, hnk]
        have hXn : ∀ ω, X n ω = a n := fun ω => by simp [X, hnk]
        rw [heq, hFn, condExp_bot, h_int_Xk]
        exact Filter.Eventually.of_forall (fun ω => by
          dsimp only
          rw [hXn ω, ← ha_rec n, heq])
      · have hgt : ¬ (n + 1 < k) ∧ n + 1 ≠ k := ⟨hlt, heq⟩
        have hXsucc : X (n + 1) = 0 := by
          funext ω
          simp [X, hgt.1, hgt.2]
        rw [hXsucc, condExp_zero]
        exact Filter.Eventually.of_forall (fun ω => by
          have h1 : 0 ≤ ρ * X n ω := mul_nonneg hρ0.le (hX_nonneg n ω)
          dsimp
          linarith)
  · have h_compl : ∀ ω ∉ {ω : Bool | M ≤ X k ω}, X k ω = 0 := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_le] at hω
      cases ω with
      | true =>
        simp [X] at hω
      | false =>
        simp [X]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h_compl, h_int_Xk]

theorem OMA.solution : type_of% @OMA.S_mo_392480.main := by
  refine ⟨?_, ?_⟩
  · intro Ω m μ hprob ℱ X ρ c hρ0 hρ1 hc hadapt hX_int hX_nonneg hdrift k M
    calc
      ∫ ω in {ω | M ≤ X k ω}, X k ω ∂μ
          ≤ ∫ ω, X k ω ∂μ :=
        setIntegral_le_integral (hX_int k) (Filter.Eventually.of_forall (hX_nonneg k))
      _ ≤ ρ ^ k * (∫ ω, X 0 ω ∂μ) + c * (1 - ρ ^ k) / (1 - ρ) :=
        expectation_bound Ω μ ℱ X ρ c hρ0 hρ1 hX_int hdrift k
  · exact tightness_witness
