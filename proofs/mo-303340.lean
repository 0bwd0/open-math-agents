import OMAStatements.S_mo_303340

/-!
Disproof of MathOverflow 303340 (`OMA.S_mo_303340.main`).

Take `H = lp (fun _ : ℕ => ℝ) 2` (real `ℓ²(ℕ)`), `d = 1`, `p = ∞`, and define
`T : H →L[ℝ] L^∞(ℝ¹)` by `(T x)(t) = (x 0 + x ⌊t 0⌋) / √2` for `t 0 ≥ 1` and `0` otherwise.
Then `‖T‖ = 1`, each `fₙ = e₀ + eₙ` (`n ≥ 1`) satisfies `‖T fₙ‖ = √2 = ‖T‖ * ‖fₙ‖`,
`fₙ → e₀` weakly in `H`, yet `‖T e₀‖ ≤ 1 / √2 < 1 = ‖T‖ * ‖e₀‖`, so the set of norming
vectors is not weakly closed.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal lp

namespace OMA.Proof_mo_303340

noncomputable abbrev H := lp (fun _ : ℕ => ℝ) 2
noncomputable abbrev E1 := EuclideanSpace ℝ (Fin 1)

lemma separable_H : TopologicalSpace.SeparableSpace H := by
  classical
  let qvec : (ℕ →₀ ℚ) → H := fun q => ∑ i ∈ q.support, lp.single 2 i (q i : ℝ)
  refine ⟨⟨Set.range qvec, Set.countable_range qvec, ?_⟩⟩
  rw [Metric.dense_iff]
  intro x ε hε
  have hsum : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, lp.single (E := fun _ : ℕ => ℝ) 2 i (x i))
      atTop (𝓝 x) :=
    (lp.hasSum_single (by norm_num) x).tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hsum
  obtain ⟨N, hs⟩ := hsum (ε / 2) (by linarith)
  let s := Finset.range N
  have h_approx : ∀ i ∈ s, ∃ q : ℚ, |x i - (q : ℝ)| < ε / (2 * (s.card + 1)) := by
    intro i _
    have hd : 0 < ε / (2 * ((s.card : ℝ) + 1)) := by positivity
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x i - ε / (2 * ((s.card : ℝ) + 1)) <
        x i + ε / (2 * ((s.card : ℝ) + 1)) by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose qf hqf using fun i : s => h_approx i.1 i.2
  let q : ℕ →₀ ℚ := Finsupp.onFinset s (fun i => if h : i ∈ s then qf ⟨i, h⟩ else 0)
    (fun i hi => by
      by_contra hnot
      simp [hnot] at hi)
  refine ⟨qvec q, ?_, Set.mem_range_self q⟩
  rw [Metric.mem_ball]
  have hdist1 : dist (∑ i ∈ s, lp.single (E := fun _ : ℕ => ℝ) 2 i (x i)) x < ε / 2 :=
    hs N le_rfl
  have hdiff : ∑ i ∈ s, lp.single (E := fun _ : ℕ => ℝ) 2 i (x i) - qvec q =
      ∑ i ∈ s, lp.single (E := fun _ : ℕ => ℝ) 2 i (x i - (q i : ℝ)) := by
    have hsub : q.support ⊆ s := Finsupp.support_onFinset_subset
    have hq_sum : qvec q = ∑ i ∈ s, lp.single (E := fun _ : ℕ => ℝ) 2 i (q i : ℝ) := by
      unfold qvec
      refine Finset.sum_subset hsub fun i _ hi => ?_
      have hqi : q i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [hqi]
    rw [hq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [lp.single_sub]
  have hdist2 : dist (∑ i ∈ s, lp.single (E := fun _ : ℕ => ℝ) 2 i (x i)) (qvec q) < ε / 2 := by
    rw [dist_eq_norm, hdiff]
    calc
      ‖∑ i ∈ s, lp.single (E := fun _ : ℕ => ℝ) 2 i (x i - (q i : ℝ))‖
          ≤ ∑ i ∈ s, ‖lp.single (E := fun _ : ℕ => ℝ) 2 i (x i - (q i : ℝ))‖ :=
        norm_sum_le _ _
      _ = ∑ i ∈ s, |x i - (q i : ℝ)| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lp.norm_single (by norm_num), Real.norm_eq_abs]
      _ ≤ ∑ _i ∈ s, (ε / (2 * (s.card + 1))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hqi : q i = qf ⟨i, hi⟩ := by simp [q, hi]
        rw [hqi]
        exact (hqf ⟨i, hi⟩).le
      _ = s.card * (ε / (2 * (s.card + 1))) := by simp
      _ < ε / 2 := by
        have hs_lt : (s.card : ℝ) < (s.card : ℝ) + 1 := by linarith
        calc
          (s.card : ℝ) * (ε / (2 * ((s.card : ℝ) + 1)))
              < ((s.card : ℝ) + 1) * (ε / (2 * ((s.card : ℝ) + 1))) := by gcongr
          _ = ε / 2 := by
            have hne : (s.card : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]
  calc
    dist (qvec q) x ≤ dist (qvec q) (∑ i ∈ s, lp.single (E := fun _ : ℕ => ℝ) 2 i (x i)) +
        dist (∑ i ∈ s, lp.single (E := fun _ : ℕ => ℝ) 2 i (x i)) x := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact hdist2) hdist1
    _ = ε := add_halves ε

noncomputable def gFun (x : H) (t : E1) : ℝ :=
  if 1 ≤ t 0 then (x 0 + x (Nat.floor (t 0))) / Real.sqrt 2 else 0

lemma measurable_floor_coord : Measurable (fun t : E1 => Nat.floor (t 0)) := by
  refine measurable_to_countable' fun n => ?_
  have hcont : Continuous (fun t : E1 => t 0) := PiLp.continuous_apply 2 (fun _ => ℝ) 0
  rcases eq_or_ne n 0 with rfl | hn
  · have h_eq : (fun t : E1 => Nat.floor (t 0)) ⁻¹' {0} = {t : E1 | t 0 < 1} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Nat.floor_eq_zero]
    rw [h_eq]
    exact isOpen_lt hcont continuous_const |>.measurableSet
  · have h_eq : (fun t : E1 => Nat.floor (t 0)) ⁻¹' {n} =
        {t : E1 | (n : ℝ) ≤ t 0 ∧ t 0 < (n : ℝ) + 1} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        have hpos : 0 < Nat.floor (t 0) := by omega
        have ht0 : 0 ≤ t 0 := by
          by_contra hlt
          rw [Nat.floor_of_nonpos (not_le.mp hlt).le] at hpos
          omega
        rw [← h]
        exact ⟨Nat.floor_le ht0, Nat.lt_floor_add_one (t 0)⟩
      · rintro ⟨h1, h2⟩
        exact Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) h1) |>.mpr ⟨h1, h2⟩
    rw [h_eq]
    exact (isClosed_le continuous_const hcont).measurableSet.inter
      (isOpen_lt hcont continuous_const).measurableSet

lemma measurable_gFun (x : H) : Measurable (gFun x) := by
  unfold gFun
  have hcont : Continuous (fun t : E1 => t 0) := PiLp.continuous_apply 2 (fun _ => ℝ) 0
  refine Measurable.ite (isClosed_le continuous_const hcont).measurableSet ?_ measurable_const
  refine (measurable_const.add ?_).div_const _
  exact (measurable_of_countable _).comp measurable_floor_coord

lemma norm_sq_ge_two_coords (x : H) {n : ℕ} (hn : n ≠ 0) :
    (x 0) ^ 2 + (x n) ^ 2 ≤ ‖x‖ ^ 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum : Summable (fun i : ℕ => ‖x i‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp x).summable hp
  have h_eq : ‖x‖ ^ (2 : ℝ≥0∞).toReal = ∑' i : ℕ, ‖x i‖ ^ (2 : ℝ≥0∞).toReal :=
    lp.norm_rpow_eq_tsum hp x
  have hle := hsum.sum_le_tsum ({0, n} : Finset ℕ) (fun i _ => by positivity)
  rw [← h_eq] at hle
  have hpair : ∑ i ∈ ({0, n} : Finset ℕ), ‖x i‖ ^ (2 : ℝ≥0∞).toReal = (x 0) ^ 2 + (x n) ^ 2 := by
    rw [Finset.sum_pair hn.symm]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hpair] at hle
  simpa using hle

lemma gFun_bound (x : H) (t : E1) : ‖gFun x t‖ ≤ ‖x‖ := by
  rw [Real.norm_eq_abs]
  unfold gFun
  split_ifs with ht
  · have hn_ge : 1 ≤ Nat.floor (t 0) := Nat.floor_pos.mpr ht
    have hn_ne : Nat.floor (t 0) ≠ 0 := by omega
    have hcoord := norm_sq_ge_two_coords x hn_ne
    have hsq : (|((x 0 + x (Nat.floor (t 0))) / Real.sqrt 2)|) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
      have h1 : (x 0 + x (Nat.floor (t 0))) ^ 2 ≤ 2 * ((x 0) ^ 2 + (x (Nat.floor (t 0))) ^ 2) := by
        nlinarith [sq_nonneg (x 0 - x (Nat.floor (t 0)))]
      linarith
    exact abs_le_of_sq_le_sq' hsq (norm_nonneg x) |>.2
  · simp [norm_nonneg]

lemma gFun_memLp (x : H) : MemLp (gFun x) ⊤ (volume : Measure E1) :=
  memLp_top_of_bound (measurable_gFun x).aestronglyMeasurable ‖x‖
    (Filter.Eventually.of_forall (gFun_bound x))

noncomputable def T_lm : H →ₗ[ℝ] Lp ℝ ⊤ (volume : Measure E1) where
  toFun x := (gFun_memLp x).toLp (gFun x)
  map_add' x y := by
    rw [← MemLp.toLp_add (gFun_memLp x) (gFun_memLp y)]
    congr 1
    ext t
    unfold gFun
    by_cases h : 1 ≤ t 0
    · simp only [h, ↓reduceIte, Pi.add_apply, lp.coeFn_add]
      ring
    · simp [h]
  map_smul' c x := by
    rw [RingHom.id_apply]
    ext1
    refine (MemLp.coeFn_toLp (gFun_memLp (c • x))).trans ?_
    filter_upwards [(MemLp.coeFn_toLp (gFun_memLp x)),
      (Lp.coeFn_smul c ((gFun_memLp x).toLp (gFun x)))] with t ht1 ht2
    rw [ht2, Pi.smul_apply, ht1, smul_eq_mul]
    unfold gFun
    by_cases h : 1 ≤ t 0
    · simp only [h, ↓reduceIte, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      ring
    · simp [h]

lemma norm_T_lm_le (x : H) : ‖T_lm x‖ ≤ ‖x‖ := by
  change ‖(gFun_memLp x).toLp (gFun x)‖ ≤ ‖x‖
  rw [MeasureTheory.Lp.norm_toLp]
  have hC : eLpNorm (gFun x) ⊤ (volume : Measure E1) ≤ ENNReal.ofReal ‖x‖ := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall (gFun_bound x))
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg x) hC

noncomputable def T : H →L[ℝ] Lp ℝ ⊤ (volume : Measure E1) :=
  T_lm.mkContinuous 1 fun x => by
    rw [one_mul]
    exact norm_T_lm_le x

lemma norm_T_le_one : ‖T‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le T_lm (by norm_num) _

lemma norm_single_zero_add {n : ℕ} (hn : 1 ≤ n) :
    ‖lp.single (E := fun _ : ℕ => ℝ) 2 0 1 + lp.single (E := fun _ : ℕ => ℝ) 2 n 1‖ = Real.sqrt 2 := by
  let fn : H := lp.single (E := fun _ : ℕ => ℝ) 2 0 1 + lp.single (E := fun _ : ℕ => ℝ) 2 n 1
  have hne : (0 : ℕ) ≠ n := by omega
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h_eq : ‖fn‖ ^ (2 : ℝ≥0∞).toReal = ∑' i : ℕ, ‖fn i‖ ^ (2 : ℝ≥0∞).toReal :=
    lp.norm_rpow_eq_tsum hp fn
  have h_tsum : ∑' i : ℕ, ‖fn i‖ ^ (2 : ℝ≥0∞).toReal = 2 := by
    rw [tsum_eq_sum (s := ({0, n} : Finset ℕ))]
    · rw [Finset.sum_pair hne]
      simp [fn, hne, hne.symm]
      norm_num
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [fn, hi.1, hi.2]
  rw [h_tsum] at h_eq
  have hsq : ‖fn‖ ^ 2 = 2 := by simpa using h_eq
  rw [← Real.sqrt_sq (norm_nonneg fn), hsq]

lemma volume_Ioo_E1 (n : ℕ) :
    0 < (volume : Measure E1) {t : E1 | (n : ℝ) < t 0 ∧ t 0 < (n : ℝ) + 1} := by
  have hcont : Continuous (fun t : E1 => t 0) := PiLp.continuous_apply 2 (fun _ => ℝ) 0
  have hopen : IsOpen {t : E1 | (n : ℝ) < t 0 ∧ t 0 < (n : ℝ) + 1} :=
    (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
  have hne : ({t : E1 | (n : ℝ) < t 0 ∧ t 0 < (n : ℝ) + 1} : Set E1).Nonempty := by
    refine ⟨WithLp.toLp 2 (fun _ : Fin 1 => (n : ℝ) + 1 / 2), ?_⟩
    change (n : ℝ) < (n : ℝ) + 1 / 2 ∧ (n : ℝ) + 1 / 2 < (n : ℝ) + 1
    constructor <;> linarith
  exact hopen.measure_pos volume hne

lemma norm_T_single_zero_add {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt 2 ≤ ‖T (lp.single (E := fun _ : ℕ => ℝ) 2 0 1 +
      lp.single (E := fun _ : ℕ => ℝ) 2 n 1)‖ := by
  let fn : H := lp.single (E := fun _ : ℕ => ℝ) 2 0 1 + lp.single (E := fun _ : ℕ => ℝ) 2 n 1
  by_contra hlt
  push Not at hlt
  let S : Set E1 := {t : E1 | (n : ℝ) < t 0 ∧ t 0 < (n : ℝ) + 1}
  have hpos : 0 < (volume : Measure E1) S := volume_Ioo_E1 n
  have hae1 : ∀ᵐ t ∂(volume : Measure E1), ‖(T fn : E1 → ℝ) t‖ ≤ ‖T fn‖ := by
    have h_ess : ∀ᵐ t ∂(volume : Measure E1),
        ‖(T fn : E1 → ℝ) t‖ₑ ≤ eLpNorm (T fn : E1 → ℝ) ⊤ volume := by
      simpa [eLpNorm_exponent_top] using ae_le_eLpNormEssSup (f := (T fn : E1 → ℝ)) (μ := volume)
    have h_eq : eLpNorm (T fn : E1 → ℝ) ⊤ volume = ENNReal.ofReal ‖T fn‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top (T fn)).ne]
    filter_upwards [h_ess] with t ht
    rw [h_eq, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _),
      ← Real.norm_eq_abs] at ht
    exact ht
  have hae2 : (T fn : E1 → ℝ) =ᵐ[volume] gFun fn :=
    MemLp.coeFn_toLp (gFun_memLp fn)
  have hae : ∀ᵐ t ∂(volume : Measure E1), ‖gFun fn t‖ ≤ ‖T fn‖ := by
    filter_upwards [hae1, hae2] with t ht1 ht2
    rwa [← ht2]
  have hex : ∃ t ∈ S, ‖gFun fn t‖ ≤ ‖T fn‖ := by
    by_contra hall
    push Not at hall
    have hsub : S ⊆ {t | ¬ ‖gFun fn t‖ ≤ ‖T fn‖} := fun t ht => not_le.mpr (hall t ht)
    exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hae))
  rcases hex with ⟨t, htS, htle⟩
  have ht1 : 1 ≤ t 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [htS.1]
  have hfl : Nat.floor (t 0) = n :=
    Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) htS.1.le) |>.mpr ⟨htS.1.le, htS.2⟩
  have hgval : gFun fn t = Real.sqrt 2 := by
    unfold gFun
    rw [if_pos ht1, hfl]
    have hne : (0 : ℕ) ≠ n := by omega
    have hf0 : fn 0 = 1 := by simp [fn, hne]
    have hfn : fn n = 1 := by simp [fn, hne.symm]
    rw [hf0, hfn]
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsq]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hgval, Real.norm_of_nonneg (Real.sqrt_nonneg 2)] at htle
  linarith

lemma norm_T_eq_one : ‖T‖ = 1 := by
  apply le_antisymm norm_T_le_one
  let f1 : H := lp.single (E := fun _ : ℕ => ℝ) 2 0 1 + lp.single (E := fun _ : ℕ => ℝ) 2 1 1
  have h1 : Real.sqrt 2 ≤ ‖T f1‖ := norm_T_single_zero_add (le_refl 1)
  have h2 : ‖T f1‖ ≤ ‖T‖ * ‖f1‖ := T.le_opNorm f1
  have h3 : ‖f1‖ = Real.sqrt 2 := norm_single_zero_add (le_refl 1)
  rw [h3] at h2
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

lemma norm_T_single_zero_le :
    ‖T (lp.single (E := fun _ : ℕ => ℝ) 2 0 1)‖ ≤ 1 / Real.sqrt 2 := by
  let e0 : H := lp.single (E := fun _ : ℕ => ℝ) 2 0 1
  change ‖(gFun_memLp e0).toLp (gFun e0)‖ ≤ 1 / Real.sqrt 2
  rw [MeasureTheory.Lp.norm_toLp]
  have hC : eLpNorm (gFun e0) ⊤ (volume : Measure E1) ≤ ENNReal.ofReal (1 / Real.sqrt 2) := by
    rw [eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    unfold gFun
    split_ifs with ht0
    · have hn_ge : 1 ≤ Nat.floor (t 0) := Nat.floor_pos.mpr ht0
      have hne : Nat.floor (t 0) ≠ 0 := by omega
      have he00 : e0 0 = 1 := by simp [e0]
      have he0n : e0 (Nat.floor (t 0)) = 0 := by simp [e0, hne]
      rw [he00, he0n, add_zero, abs_of_nonneg (by positivity)]
    · rw [abs_zero]
      positivity
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hC

lemma tendsto_weak_e0 :
    Tendsto (fun n : ℕ => toWeakSpace ℝ H
      (lp.single (E := fun _ : ℕ => ℝ) 2 0 1 + lp.single (E := fun _ : ℕ => ℝ) 2 (n + 1) 1))
      atTop (𝓝 (toWeakSpace ℝ H (lp.single (E := fun _ : ℕ => ℝ) 2 0 1))) := by
  have h_inj : Function.Injective (topDualPairing ℝ H).flip := by
    intro x y hxy
    have h0 : (InnerProductSpace.toDual ℝ H (x - y)) x = (InnerProductSpace.toDual ℝ H (x - y)) y := by
      have h1 := LinearMap.ext_iff.mp hxy (InnerProductSpace.toDual ℝ H (x - y))
      simpa using h1
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply, ← sub_eq_zero,
      ← inner_sub_right, real_inner_self_eq_norm_sq] at h0
    have hn : ‖x - y‖ = 0 := sq_eq_zero_iff.mp h0
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  let B := (topDualPairing ℝ H).flip
  let f_wb : ℕ → WeakBilin B := fun n =>
    lp.single (E := fun _ : ℕ => ℝ) 2 0 1 + lp.single (E := fun _ : ℕ => ℝ) 2 (n + 1) 1
  let x_wb : WeakBilin B := lp.single (E := fun _ : ℕ => ℝ) 2 0 1
  have h_wb : Tendsto f_wb atTop (𝓝 x_wb) := by
    rw [WeakBilin.tendsto_iff_forall_eval_tendsto _ h_inj]
    intro φ
    obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective φ
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hv_sum : Summable (fun n : ℕ => ‖v n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (lp.memℓp v).summable hp
    have hv_lim : Tendsto (fun n : ℕ => v (n + 1)) atTop (𝓝 0) := by
      have hlim2 : Tendsto (fun n : ℕ => ‖v n‖ ^ (2 : ℝ)) atTop (𝓝 0) := by
        simpa using hv_sum.tendsto_atTop_zero
      have hlim_abs : Tendsto (fun n : ℕ => ‖v n‖) atTop (𝓝 0) := by
        have hsq : (fun n : ℕ => ‖v n‖) = fun n => Real.sqrt (‖v n‖ ^ (2 : ℝ)) := by
          ext n
          rw [Real.rpow_two, Real.sqrt_sq (norm_nonneg _)]
        rw [hsq]
        have hsqrt0 : Tendsto (fun n : ℕ => Real.sqrt (‖v n‖ ^ (2 : ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp hlim2
        simpa using hsqrt0
      have h0 : Tendsto (fun n : ℕ => v n) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hlim_abs
      exact h0.comp (tendsto_add_atTop_nat 1)
    have h_eval : ∀ n : ℕ,
        (InnerProductSpace.toDual ℝ H) v
          (lp.single (E := fun _ : ℕ => ℝ) 2 0 1 + lp.single (E := fun _ : ℕ => ℝ) 2 (n + 1) 1) =
          (InnerProductSpace.toDual ℝ H) v (lp.single (E := fun _ : ℕ => ℝ) 2 0 1) + v (n + 1) := by
      intro n
      rw [map_add]
      congr 1
      rw [InnerProductSpace.toDual_apply_apply, lp.inner_eq_tsum]
      rw [tsum_eq_single (n + 1)]
      · simp
      · intro i hi
        simp [hi]
    change Tendsto (fun n : ℕ => (InnerProductSpace.toDual ℝ H) v
        (lp.single (E := fun _ : ℕ => ℝ) 2 0 1 + lp.single (E := fun _ : ℕ => ℝ) 2 (n + 1) 1))
      atTop (𝓝 ((InnerProductSpace.toDual ℝ H) v (lp.single (E := fun _ : ℕ => ℝ) 2 0 1)))
    simp_rw [h_eval]
    simpa using tendsto_const_nhds.add hv_lim
  exact h_wb

end OMA.Proof_mo_303340

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303340.main) := by
  intro hmain
  have : TopologicalSpace.SeparableSpace OMA.Proof_mo_303340.H := OMA.Proof_mo_303340.separable_H
  have hclosed := hmain OMA.Proof_mo_303340.H 1 ⊤ (by norm_num) (by norm_num) OMA.Proof_mo_303340.T
  let M : Set OMA.Proof_mo_303340.H :=
    {f | ‖OMA.Proof_mo_303340.T f‖ = ‖OMA.Proof_mo_303340.T‖ * ‖f‖}
  have h_mem : ∀ n : ℕ,
      toWeakSpace ℝ OMA.Proof_mo_303340.H
        (lp.single (E := fun _ : ℕ => ℝ) 2 0 1 + lp.single (E := fun _ : ℕ => ℝ) 2 (n + 1) 1) ∈
        toWeakSpace ℝ OMA.Proof_mo_303340.H '' M := by
    intro n
    refine ⟨_, ?_, rfl⟩
    show ‖OMA.Proof_mo_303340.T _‖ = ‖OMA.Proof_mo_303340.T‖ * ‖_‖
    have hn : 1 ≤ n + 1 := Nat.succ_pos n
    have hnorm : ‖lp.single (E := fun _ : ℕ => ℝ) 2 0 1 +
        lp.single (E := fun _ : ℕ => ℝ) 2 (n + 1) 1‖ = Real.sqrt 2 :=
      OMA.Proof_mo_303340.norm_single_zero_add hn
    have hge : Real.sqrt 2 ≤ ‖OMA.Proof_mo_303340.T
        (lp.single (E := fun _ : ℕ => ℝ) 2 0 1 + lp.single (E := fun _ : ℕ => ℝ) 2 (n + 1) 1)‖ :=
      OMA.Proof_mo_303340.norm_T_single_zero_add hn
    have hle : ‖OMA.Proof_mo_303340.T
        (lp.single (E := fun _ : ℕ => ℝ) 2 0 1 + lp.single (E := fun _ : ℕ => ℝ) 2 (n + 1) 1)‖ ≤
        ‖OMA.Proof_mo_303340.T‖ * ‖lp.single (E := fun _ : ℕ => ℝ) 2 0 1 +
          lp.single (E := fun _ : ℕ => ℝ) 2 (n + 1) 1‖ :=
      OMA.Proof_mo_303340.T.le_opNorm _
    rw [OMA.Proof_mo_303340.norm_T_eq_one, one_mul]
    rw [OMA.Proof_mo_303340.norm_T_eq_one, one_mul, hnorm] at hle
    linarith [hge, hle, hnorm]
  have he0_clos : toWeakSpace ℝ OMA.Proof_mo_303340.H (lp.single (E := fun _ : ℕ => ℝ) 2 0 1) ∈
      closure (toWeakSpace ℝ OMA.Proof_mo_303340.H '' M) :=
    mem_closure_of_tendsto OMA.Proof_mo_303340.tendsto_weak_e0 (Filter.Eventually.of_forall h_mem)
  rw [hclosed.closure_eq] at he0_clos
  rcases he0_clos with ⟨f, hfM, hfeq⟩
  have hfe : f = lp.single (E := fun _ : ℕ => ℝ) 2 0 1 := (toWeakSpace ℝ OMA.Proof_mo_303340.H).injective hfeq
  subst hfe
  have hnorm_e0 : ‖lp.single (E := fun _ : ℕ => ℝ) 2 0 (1 : ℝ)‖ = 1 := by
    rw [lp.norm_single (by norm_num), norm_one]
  have hTe0 : ‖OMA.Proof_mo_303340.T (lp.single (E := fun _ : ℕ => ℝ) 2 0 1)‖ ≤ 1 / Real.sqrt 2 :=
    OMA.Proof_mo_303340.norm_T_single_zero_le
  have h_eq : ‖OMA.Proof_mo_303340.T (lp.single (E := fun _ : ℕ => ℝ) 2 0 1)‖ = 1 := by
    have := hfM
    change ‖OMA.Proof_mo_303340.T _‖ = ‖OMA.Proof_mo_303340.T‖ * ‖_‖ at this
    rw [OMA.Proof_mo_303340.norm_T_eq_one, one_mul, hnorm_e0] at this
    exact this
  have hsqrt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt1 : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (by positivity)]
    exact hsqrt
  linarith
