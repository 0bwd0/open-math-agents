import OMAStatements.S_mo_112703
import Mathlib

open MeasureTheory ProbabilityTheory Set OMA.S_mo_112703

private lemma acceptRegion_compl (M : ℕ) (t : ℝ) :
    (acceptRegion M t)ᶜ = Set.univ.pi (fun _ : Fin M => Set.Iic t) := by
  ext y
  simp [acceptRegion, Pi.le_def]

private lemma measurableSet_acceptRegion (M : ℕ) (t : ℝ) :
    MeasurableSet (acceptRegion M t) := by
  rw [← compl_compl (acceptRegion M t), acceptRegion_compl]
  exact (MeasurableSet.univ_pi (fun _ => measurableSet_Iic)).compl

private lemma isProbabilityMeasure_blackBoxMeasure {N : ℕ} (hN : 0 < N)
    {rates : Fin N → ℝ} (hr : ∀ i, 0 < rates i) :
    IsProbabilityMeasure (blackBoxMeasure rates) := by
  constructor
  simp only [blackBoxMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul]
  have h1 : ∀ i : Fin N, expMeasure (rates i) Set.univ = 1 := fun i => by
    have := isProbabilityMeasure_expMeasure (hr i)
    exact measure_univ
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)) (ENNReal.natCast_ne_top N)

private lemma blackBoxMeasure_real_Iic {N : ℕ} (hN : 0 < N)
    {rates : Fin N → ℝ} (hr : ∀ i, 0 < rates i) {t : ℝ} (ht : 0 ≤ t) :
    (blackBoxMeasure rates).real (Set.Iic t) =
      1 - (∑ i : Fin N, Real.exp (-(rates i * t))) / (N : ℝ) := by
  rw [measureReal_def, blackBoxMeasure]
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin N)), expMeasure (rates i) (Set.Iic t) ≠ ⊤ := by
    intro i _
    have := isProbabilityMeasure_expMeasure (hr i)
    exact measure_ne_top _ _
  rw [ENNReal.toReal_sum hfin]
  have hterm : ∀ i : Fin N,
      (expMeasure (rates i) (Set.Iic t)).toReal = 1 - Real.exp (-(rates i * t)) := by
    intro i
    have := isProbabilityMeasure_expMeasure (hr i)
    rw [← measureReal_def, ← cdf_eq_real, cdf_expMeasure_eq (hr i) t, if_pos ht]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [mul_sub, inv_mul_cancel₀ hN0, inv_mul_eq_div]

private lemma sampleMeasure_real_acceptRegion_compl {N : ℕ} (hN : 0 < N)
    {rates : Fin N → ℝ} (hr : ∀ i, 0 < rates i) (M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (sampleMeasure rates M).real (acceptRegion M t)ᶜ =
      (1 - (∑ i : Fin N, Real.exp (-(rates i * t))) / (N : ℝ)) ^ M := by
  have : IsProbabilityMeasure (blackBoxMeasure rates) :=
    isProbabilityMeasure_blackBoxMeasure hN hr
  rw [acceptRegion_compl, sampleMeasure, measureReal_def, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rw [← measureReal_def, blackBoxMeasure_real_Iic hN hr ht]

private lemma one_sub_pow_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (M : ℕ) :
    1 - (1 - p) ^ M ≤ (M : ℝ) * p := by
  induction M with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
    have h2 : (1 - p) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    push_cast
    rw [pow_succ]
    nlinarith

private lemma one_sub_pow_le_exp {p : ℝ} (hp1 : p ≤ 1) (M : ℕ) :
    (1 - p) ^ M ≤ Real.exp (-((M : ℝ) * p)) := by
  have h1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  calc (1 - p) ^ M ≤ (Real.exp (-p)) ^ M := pow_le_pow_left₀ (by linarith) h1 M
    _ = Real.exp ((M : ℝ) * (-p)) := (Real.exp_nat_mul (-p) M).symm
    _ = Real.exp (-((M : ℝ) * p)) := by ring_nf

theorem OMA.solution : type_of% @OMA.S_mo_112703.main := by
  intro N hN lq w δ hlq hw0 hw1 hδ0 hδ1
  dsimp only
  set L : ℝ := (N : ℝ) * Real.log (1 / δ) + 1
  set r : ℝ := (2 * L / δ) ^ (w / (1 - w))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hL1 : 1 < L := by
    dsimp [L]
    nlinarith
  have hLpos : 0 < L := by linarith
  have h2Lδ_gt1 : 1 < 2 * L / δ := by
    rw [one_lt_div hδ0]
    linarith
  have h2Lδ_pos : 0 < 2 * L / δ := by linarith
  have hw_ratio_pos : 0 < w / (1 - w) := div_pos hw0 (by linarith)
  have hr_gt1 : 1 < r := Real.one_lt_rpow h2Lδ_gt1 hw_ratio_pos
  have hr_pos : 0 < r := by linarith
  have hlogr : Real.log r = (w / (1 - w)) * Real.log (2 * L / δ) := by
    dsimp [r]
    rw [Real.log_rpow h2Lδ_pos]
  have ht_eq : threshold N lq w δ = Real.log r / lq := by
    dsimp [threshold]
    rw [← hlogr]
  have ht_pos : 0 < threshold N lq w δ := by
    rw [ht_eq]
    exact div_pos (Real.log_pos hr_gt1) hlq
  have ht_nonneg : 0 ≤ threshold N lq w δ := le_of_lt ht_pos
  have hM_eq : sampleCount N w δ = Nat.ceil (L * r) := rfl
  have hexp_lq : Real.exp (-(lq * threshold N lq w δ)) = r⁻¹ := by
    rw [ht_eq, mul_div_cancel₀ _ (ne_of_gt hlq), Real.exp_neg, Real.exp_log hr_pos]
  have hexp_lqw : Real.exp (-((lq / w) * threshold N lq w δ)) = r ^ (-(1 / w)) := by
    rw [ht_eq, show -((lq / w) * (Real.log r / lq)) = Real.log r * (-(1 / w)) by
      field_simp [ne_of_gt hlq, ne_of_gt hw0]]
    rw [← Real.rpow_def_of_pos hr_pos]
  refine ⟨measurableSet_acceptRegion _ _, ?_, ?_⟩
  · -- Case H₀: ∀ i, lq ≤ rates i * w
    intro rates hrates
    have hpos : ∀ i, 0 < rates i := fun i => by
      have hi := hrates i
      nlinarith
    have : IsProbabilityMeasure (blackBoxMeasure rates) :=
      isProbabilityMeasure_blackBoxMeasure hN hpos
    have : IsProbabilityMeasure (sampleMeasure rates (sampleCount N w δ)) := by
      dsimp [sampleMeasure]
      infer_instance
    set p0 : ℝ := (∑ i : Fin N, Real.exp (-(rates i * threshold N lq w δ))) / (N : ℝ)
    have hp0_nonneg : 0 ≤ p0 := by
      dsimp [p0]
      exact div_nonneg (Finset.sum_nonneg (fun i _ => le_of_lt (Real.exp_pos _))) (le_of_lt hNpos)
    have hp0_le : p0 ≤ r ^ (-(1 / w)) := by
      rw [← hexp_lqw]
      dsimp [p0]
      rw [div_le_iff₀ hNpos]
      calc ∑ i : Fin N, Real.exp (-(rates i * threshold N lq w δ))
          ≤ ∑ _i : Fin N, Real.exp (-((lq / w) * threshold N lq w δ)) := by
            apply Finset.sum_le_sum
            intro i _
            apply Real.exp_le_exp.mpr
            have hle : lq / w ≤ rates i := (div_le_iff₀ hw0).mpr (hrates i)
            nlinarith
        _ = Real.exp (-((lq / w) * threshold N lq w δ)) * (N : ℝ) := by
            simp [mul_comm]
    have hp0_le1 : p0 ≤ 1 := by
      calc p0 ≤ r ^ (-(1 / w)) := hp0_le
        _ ≤ 1 := by
          rw [← hexp_lqw]
          exact Real.exp_le_one_iff.mpr (by
            have : 0 ≤ (lq / w) * threshold N lq w δ :=
              mul_nonneg (le_of_lt (div_pos hlq hw0)) ht_nonneg
            linarith)
    have hprob : (sampleMeasure rates (sampleCount N w δ)).real
        (acceptRegion (sampleCount N w δ) (threshold N lq w δ)) =
        1 - (1 - p0) ^ (sampleCount N w δ) := by
      have hcompl := probReal_compl_eq_one_sub
        (μ := sampleMeasure rates (sampleCount N w δ))
        (measurableSet_acceptRegion (sampleCount N w δ) (threshold N lq w δ))
      have hval := sampleMeasure_real_acceptRegion_compl hN hpos
        (sampleCount N w δ) ht_nonneg
      linarith
    rw [hprob]
    have hM_le : (sampleCount N w δ : ℝ) ≤ 2 * L * r := by
      rw [hM_eq]
      have hceil : (Nat.ceil (L * r) : ℝ) < L * r + 1 :=
        Nat.ceil_lt_add_one (le_of_lt (mul_pos hLpos hr_pos))
      have hLr1 : 1 < L * r := by nlinarith
      linarith
    have hpow_id : 2 * L * r * r ^ (-(1 / w)) = δ := by
      have hmul : r * r ^ (-(1 / w)) = r ^ (1 - 1 / w) := by
        calc r * r ^ (-(1 / w))
            = r ^ (1 : ℝ) * r ^ (-(1 / w)) := by rw [Real.rpow_one]
          _ = r ^ (1 + -(1 / w)) := (Real.rpow_add hr_pos 1 (-(1 / w))).symm
          _ = r ^ (1 - 1 / w) := by ring_nf
      rw [mul_assoc, hmul]
      dsimp [r]
      rw [← Real.rpow_mul (le_of_lt h2Lδ_pos)]
      have hexp : (w / (1 - w)) * (1 - 1 / w) = -1 := by
        have hw1' : 1 - w ≠ 0 := by linarith
        field_simp [ne_of_gt hw0, hw1']
        ring
      rw [hexp, Real.rpow_neg_one]
      field_simp [ne_of_gt hLpos, ne_of_gt hδ0]
    calc 1 - (1 - p0) ^ (sampleCount N w δ)
        ≤ (sampleCount N w δ : ℝ) * p0 := one_sub_pow_le_mul hp0_nonneg hp0_le1 _
      _ ≤ (2 * L * r) * r ^ (-(1 / w)) :=
          mul_le_mul hM_le hp0_le hp0_nonneg (by positivity)
      _ = δ := hpow_id
  · -- Case H₁: ∃ i₀, rates i₀ = lq
    intro rates hpos ⟨i₀, hi₀⟩ _hsep
    set p1 : ℝ := (∑ i : Fin N, Real.exp (-(rates i * threshold N lq w δ))) / (N : ℝ)
    have hp1_le1 : p1 ≤ 1 := by
      dsimp [p1]
      rw [div_le_one hNpos]
      calc ∑ i : Fin N, Real.exp (-(rates i * threshold N lq w δ))
          ≤ ∑ _i : Fin N, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            exact Real.exp_le_one_iff.mpr (by nlinarith [hpos i])
        _ = (N : ℝ) := by simp
    have hp1_ge : r⁻¹ / (N : ℝ) ≤ p1 := by
      dsimp [p1]
      apply div_le_div_of_nonneg_right _ (le_of_lt hNpos)
      have hsingle : Real.exp (-(rates i₀ * threshold N lq w δ)) ≤
          ∑ i : Fin N, Real.exp (-(rates i * threshold N lq w δ)) :=
        Finset.single_le_sum (f := fun i => Real.exp (-(rates i * threshold N lq w δ)))
          (fun i _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ i₀)
      rw [hi₀, hexp_lq] at hsingle
      exact hsingle
    rw [sampleMeasure_real_acceptRegion_compl hN hpos (sampleCount N w δ) ht_nonneg]
    have hM_ge : L * r ≤ (sampleCount N w δ : ℝ) := by
      rw [hM_eq]
      exact Nat.le_ceil (L * r)
    have hMp1 : Real.log (1 / δ) ≤ (sampleCount N w δ : ℝ) * p1 := by
      calc Real.log (1 / δ)
          ≤ L / (N : ℝ) := by
            dsimp [L]
            rw [le_div_iff₀ hNpos]
            linarith
        _ = (L * r) * (r⁻¹ / (N : ℝ)) := by
            field_simp [ne_of_gt hr_pos, ne_of_gt hNpos]
        _ ≤ (sampleCount N w δ : ℝ) * p1 :=
            mul_le_mul hM_ge hp1_ge (by positivity) (by positivity)
    calc (1 - p1) ^ (sampleCount N w δ)
        ≤ Real.exp (-((sampleCount N w δ : ℝ) * p1)) := one_sub_pow_le_exp hp1_le1 _
      _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := by
        rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]
