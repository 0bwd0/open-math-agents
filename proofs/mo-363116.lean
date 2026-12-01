import OMAStatements.S_mo_363116

/-!
Proof of `OMA.S_mo_363116.main`.
Take `I n := Set.Ioc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n)` and `e n := 1_{I n}` in `Lp ℝ p μ`,
where `μ := volume.restrict (Set.Icc (0 : ℝ) 1)`. Let `V := (Submodule.span ℝ (Set.range e)).topologicalClosure`.
Then `V` is closed and infinite-dimensional. Given `f_k ∈ V` with `‖f_k‖ ≤ 1`, approximate each
`f_k` in `Lp` by `h_k = ∑_{n < M_k} a_{k, n} e_n ∈ span (range e)` with `‖f_k - h_k‖ < 2⁻¹ ^ k`.
Disjointness of `I n` yields `‖∑_{n ∈ s} c_n e_n‖ ^ p.toReal = ∑_{n ∈ s} |c_n| ^ p.toReal * μ.real (I n)`,
so `(a_{k, n})_k` is coordinatewise bounded and has a subsequence converging coordinatewise to `b : ℕ → ℝ`.
By finite-sum bounds, `∑_{n < N} b_n e_n` is Cauchy in `Lp`, converging to `g ∈ V` with `‖g‖ ≤ 1`.
Splitting `f_{φ(k)} - g` into `f_{φ(k)} - h_{φ(k)}`, `∑_{n ∈ [N, M_{φ(k)})} a_{φ(k), n} e_n` (supported
a.e. on `⋃_{n ≥ N} I n` of measure `≤ 2⁻¹ ^ N`), `∑_{n < N} (a_{φ(k), n} - b_n) e_n`, and
`∑_{n < N} b_n e_n - g`, we obtain `TendstoInMeasure μ (fun k => ⇑(f (φ k))) atTop ⇑g`.
-/

namespace OMA.P_mo_363116

open MeasureTheory Filter
open scoped Topology ENNReal

private def I (n : ℕ) : Set ℝ :=
  Set.Ioc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n)

private lemma measurableSet_I (n : ℕ) : MeasurableSet (I n) :=
  measurableSet_Ioc

private lemma I_subset_Icc (n : ℕ) : I n ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  refine ⟨le_trans (by positivity) hx.1.le, le_trans hx.2 ?_⟩
  exact pow_le_one₀ (by positivity) (by norm_num)

private lemma pairwise_disjoint_I : Pairwise (fun m n => Disjoint (I m) (I n)) := by
  intro m n hne
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [Set.disjoint_iff]
    intro x ⟨hxm, hxn⟩
    have hpow : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ (m + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith [hxm.1, hxn.2]
  · exact False.elim (hne rfl)
  · rw [Set.disjoint_iff]
    intro x ⟨hxm, hxn⟩
    have hpow : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ (n + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith [hxn.1, hxm.2]

private lemma measure_I (n : ℕ) :
    ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) (I n) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) := by
  rw [Measure.restrict_apply (measurableSet_I n), Set.inter_eq_left.mpr (I_subset_Icc n),
    I, Real.volume_Ioc]
  congr 1
  rw [pow_succ']
  ring

private lemma measure_I_real_pos (n : ℕ) :
    0 < ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).real (I n) := by
  rw [Measure.real, measure_I, ENNReal.toReal_ofReal (by positivity)]
  positivity

private lemma measure_I_ne_top (n : ℕ) :
    ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) (I n) ≠ ⊤ := by
  rw [measure_I]
  exact ENNReal.ofReal_ne_top

private lemma measure_iUnion_ge (N : ℕ) :
    ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) (⋃ n ∈ Set.Ici N, I n) ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N) := by
  have hsub : (⋃ n ∈ Set.Ici N, I n) ⊆ Set.Ioc (0 : ℝ) ((2 : ℝ)⁻¹ ^ N) := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_Ici] at hx
    rcases hx with ⟨n, hn, hxI⟩
    refine ⟨lt_of_le_of_lt (by positivity) hxI.1, le_trans hxI.2 ?_⟩
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) hn
  refine (measure_mono hsub).trans ?_
  refine (Measure.restrict_le_self _).trans ?_
  rw [Real.volume_Ioc, sub_zero]

private lemma indicator_enorm_sum_rpow (s : Finset ℕ) (c : ℕ → ℝ) (q : ℝ) (hq : 0 < q) (x : ℝ) :
    ‖∑ n ∈ s, (I n).indicator (fun _ => c n) x‖ₑ ^ q =
      ∑ n ∈ s, (I n).indicator (fun _ => ‖c n‖ₑ ^ q) x := by
  by_cases hex : ∃ n ∈ s, x ∈ I n
  · rcases hex with ⟨n, hns, hxn⟩
    have hdisj : ∀ m ∈ s, m ≠ n → x ∉ I m := fun m _ hmn =>
      (Set.disjoint_right.mp (pairwise_disjoint_I hmn)) hxn
    rw [Finset.sum_eq_single n, Finset.sum_eq_single n]
    · simp [hxn]
    · intro m hm hmn; simp [hdisj m hm hmn]
    · intro h; exact False.elim (h hns)
    · intro m hm hmn; simp [hdisj m hm hmn]
    · intro h; exact False.elim (h hns)
  · push Not at hex
    have h0 : ∀ n ∈ s, (I n).indicator (fun _ => c n) x = 0 := fun n hn =>
      Set.indicator_of_notMem (hex n hn) _
    have h1 : ∀ n ∈ s, (I n).indicator (fun _ => ‖c n‖ₑ ^ q) x = 0 := fun n hn =>
      Set.indicator_of_notMem (hex n hn) _
    rw [Finset.sum_congr rfl h0, Finset.sum_congr rfl h1, Finset.sum_const_zero,
      Finset.sum_const_zero, enorm_zero, ENNReal.zero_rpow_of_pos hq]

private lemma lp_sum_ae {p : ℝ≥0∞} {μ : Measure ℝ}
    (e : ℕ → Lp ℝ p μ) (he : ∀ n, e n =ᵐ[μ] (I n).indicator (fun _ => (1 : ℝ)))
    (s : Finset ℕ) (c : ℕ → ℝ) :
    (⇑(∑ n ∈ s, c n • e n) : ℝ → ℝ) =ᵐ[μ]
      fun x => ∑ n ∈ s, (I n).indicator (fun _ => c n) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ p μ
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    filter_upwards [Lp.coeFn_add (a • e a |> fun _ => c a • e a) (∑ n ∈ s, c n • e n),
      Lp.coeFn_smul (c a) (e a), he a, ih] with x hadd hsmul hea hsum
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hea, hsum, smul_eq_mul]
    congr 1
    by_cases hx : x ∈ I a <;> simp [hx]

private lemma norm_sum_e_pow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpTop : p ≠ ⊤)
    (e : ℕ → Lp ℝ p ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
    (he : ∀ n, e n =ᵐ[(volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)]
      (I n).indicator (fun _ => (1 : ℝ)))
    (s : Finset ℕ) (c : ℕ → ℝ) :
    ‖∑ n ∈ s, c n • e n‖ ^ p.toReal =
      ∑ n ∈ s, |c n| ^ p.toReal *
        ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).real (I n) := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp1).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
  let f : Lp ℝ p μ := ∑ n ∈ s, c n • e n
  let g : ℝ → ℝ := fun x => ∑ n ∈ s, (I n).indicator (fun _ => c n) x
  have hfg : (⇑f : ℝ → ℝ) =ᵐ[μ] g := lp_sum_ae e he s c
  have hnorm : ‖f‖ = (eLpNorm f p μ).toReal := Lp.norm_def f
  have heLp : eLpNorm f p μ = eLpNorm g p μ := eLpNorm_congr_ae hfg
  have hdef := eLpNorm_eq_lintegral_rpow_enorm hp0 hpTop (f := g) (μ := μ)
  have hint_eq : ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ =
      ∑ n ∈ s, ‖c n‖ₑ ^ p.toReal * μ (I n) := by
    have hpt : (fun x => ‖g x‖ₑ ^ p.toReal) =
        fun x => ∑ n ∈ s, (I n).indicator (fun _ => ‖c n‖ₑ ^ p.toReal) x := by
      ext x
      exact indicator_enorm_sum_rpow s c p.toReal hq x
    rw [hpt, lintegral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n _
      rw [lintegral_indicator (measurableSet_I n), setLIntegral_const]
    · intro n _
      exact Measurable.indicator measurable_const (measurableSet_I n)
  rw [hnorm, heLp, hdef, ENNReal.toReal_rpow, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one, hint_eq, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro n _
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_enorm, Real.norm_eq_abs]
    rfl
  · intro n _
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le enorm_ne_top)
      (measure_I_ne_top n)

private lemma meas_ge_le_of_norm_lt {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpTop : p ≠ ⊤)
    {μ : Measure ℝ} (f : Lp ℝ p μ) {ε : ℝ} (hε : 0 < ε) :
    μ {x | ε ≤ ‖f x‖} ≤ ENNReal.ofReal ((‖f‖ / ε) ^ p.toReal) := by
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp1).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
  have hε0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hεTop : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmarkov := mul_meas_ge_le_pow_eLpNorm μ hp0 hpTop (Lp.aestronglyMeasurable f)
    ((ENNReal.ofReal ε) ^ p.toReal)
  have hset : {x | (ENNReal.ofReal ε) ^ p.toReal ≤ ‖f x‖ₑ ^ p.toReal} = {x | ε ≤ ‖f x‖} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [ENNReal.rpow_le_rpow_iff hq, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
  rw [hset] at hmarkov
  have hpow_pos : 0 < (ENNReal.ofReal ε) ^ p.toReal :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hε) hεTop
  have hpow_ne_top : (ENNReal.ofReal ε) ^ p.toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hq.le hεTop
  have hdiv : μ {x | ε ≤ ‖f x‖} ≤ (eLpNorm f p μ) ^ p.toReal / (ENNReal.ofReal ε) ^ p.toReal :=
    (ENNReal.le_div_iff_mul_le (Or.inl hpow_pos.ne') (Or.inl hpow_ne_top)).mpr
      (by simpa [mul_comm] using hmarkov)
  refine hdiv.trans_eq ?_
  have heLp_eq : eLpNorm f p μ = ENNReal.ofReal ‖f‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  rw [heLp_eq, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
    ENNReal.ofReal_rpow_of_nonneg hε.le hq.le,
    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hε _),
    Real.div_rpow (norm_nonneg _) hε.le]

theorem main : ∀ (p : ENNReal) [Fact (1 ≤ p)], 1 < p → p ≠ ⊤ →
    ∃ V : Submodule ℝ (Lp ℝ p ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))),
      IsClosed (V : Set (Lp ℝ p ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) ∧
      ¬ FiniteDimensional ℝ V ∧
      ∀ f : ℕ → Lp ℝ p ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)),
        (∀ n, f n ∈ V ∧ ‖f n‖ ≤ 1) →
        ∃ g ∈ V, ‖g‖ ≤ 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
          TendstoInMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
            (fun n => ⇑(f (φ n))) Filter.atTop ⇑g := by
  intro p _ hp1 hpTop
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp1).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
  have hmemLp : ∀ n : ℕ, MemLp ((I n).indicator (fun _ => (1 : ℝ))) p μ := fun n =>
    (memLp_const (1 : ℝ)).indicator (measurableSet_I n)
  let e : ℕ → Lp ℝ p μ := fun n => (hmemLp n).toLp ((I n).indicator (fun _ => (1 : ℝ)))
  have he_ae : ∀ n, e n =ᵐ[μ] (I n).indicator (fun _ => (1 : ℝ)) := fun n =>
    (hmemLp n).coeFn_toLp
  let V₀ : Submodule ℝ (Lp ℝ p μ) := Submodule.span ℝ (Set.range e)
  let V : Submodule ℝ (Lp ℝ p μ) := V₀.topologicalClosure
  have hV_closed : IsClosed (V : Set (Lp ℝ p μ)) := Submodule.isClosed_topologicalClosure V₀
  have hnorm_formula := norm_sum_e_pow hp1 hpTop e he_ae
  have he_indep : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro s c hc n hn
    have h0 : ‖∑ m ∈ s, c m • e m‖ ^ p.toReal = 0 := by rw [hc, norm_zero, Real.zero_rpow hq.ne']
    rw [hnorm_formula] at h0
    have hle : |c n| ^ p.toReal * μ.real (I n) ≤ 0 := by
      rw [← h0]
      exact Finset.single_le_sum (fun m _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (measure_I_real_pos m).le) hn
    have hnonneg : 0 ≤ |c n| ^ p.toReal * μ.real (I n) :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (measure_I_real_pos n).le
    have hmul0 : |c n| ^ p.toReal * μ.real (I n) = 0 := le_antisymm hle hnonneg
    have hrpow0 : |c n| ^ p.toReal = 0 := (mul_eq_zero.mp hmul0).resolve_right (measure_I_real_pos n).ne'
    have habs0 : |c n| = 0 := by
      by_contra hne
      have : 0 < |c n| ^ p.toReal := Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) _
      linarith
    exact abs_eq_zero.mp habs0
  have hV_inf : ¬ FiniteDimensional ℝ V := by
    intro hfd
    have he_mem : ∀ n, e n ∈ V := fun n =>
      Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨n, rfl⟩)
    let eV : ℕ → V := fun n => ⟨e n, he_mem n⟩
    have heV_indep : LinearIndependent ℝ eV := by
      rw [linearIndependent_iff']
      intro s c hc n hn
      have hc' : ∑ m ∈ s, c m • e m = 0 := by simpa using congr_arg Subtype.val hc
      exact linearIndependent_iff'.mp he_indep s c hc' n hn
    let fin_eV : Fin (Module.finrank ℝ V + 1) → V := fun i => eV i.val
    have hfin_indep : LinearIndependent ℝ fin_eV :=
      heV_indep.comp (fun i : Fin (Module.finrank ℝ V + 1) => i.val) Fin.val_injective
    have hcard := hfin_indep.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  refine ⟨V, hV_closed, hV_inf, ?_⟩
  intro f hf
  have happrox : ∀ k : ℕ, ∃ (M : ℕ) (a : ℕ → ℝ),
      (∀ n, M ≤ n → a n = 0) ∧
      ‖f k - ∑ n ∈ Finset.range M, a n • e n‖ < (2 : ℝ)⁻¹ ^ k := by
    intro k
    have hfV : f k ∈ closure (V₀ : Set (Lp ℝ p μ)) := (hf k).1
    obtain ⟨h, hhV₀, hh_dist⟩ := Metric.mem_closure_iff.mp hfV ((2 : ℝ)⁻¹ ^ k) (by positivity)
    rw [SetLike.mem_coe] at hhV₀
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hhV₀
    let M : ℕ := c.support.sup id + 1
    refine ⟨M, fun n => c n, fun n hn => Finsupp.notMem_support_iff.mp (fun hmem => ?_), ?_⟩
    · have := Finset.le_sup (f := id) hmem
      dsimp [id] at this
      omega
    · have hsum : ∑ n ∈ Finset.range M, c n • e n = h := by
        rw [← hc, Finsupp.sum]
        refine (Finset.sum_subset (fun n hn => ?_) (fun n _ hn => ?_)).symm
        · rw [Finset.mem_range]
          have := Finset.le_sup (f := id) hn
          dsimp [id] at this
          omega
        · simp [Finsupp.notMem_support_iff.mp hn]
      rwa [hsum, ← dist_eq_norm]
  choose M a ha_zero ha_dist using happrox
  have ha_norm_sum : ∀ k N : ℕ,
      ∑ n ∈ Finset.range N, |a k n| ^ p.toReal * μ.real (I n) ≤
        (‖f k‖ + (2 : ℝ)⁻¹ ^ k) ^ p.toReal := by
    intro k N
    let L := max N (M k)
    have hle1 : ∑ n ∈ Finset.range N, |a k n| ^ p.toReal * μ.real (I n) ≤
        ∑ n ∈ Finset.range L, |a k n| ^ p.toReal * μ.real (I n) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
        (fun _ _ _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (measure_I_real_pos _).le)
    have hle2 : ∑ n ∈ Finset.range L, |a k n| ^ p.toReal * μ.real (I n) =
        ‖∑ n ∈ Finset.range (M k), a k n • e n‖ ^ p.toReal := by
      rw [← hnorm_formula]
      congr 2
      refine (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) ?_).symm
      intro n _ hnM
      rw [Finset.mem_range, not_lt] at hnM
      simp [ha_zero k n hnM]
    have hnorm_le : ‖∑ n ∈ Finset.range (M k), a k n • e n‖ ≤ ‖f k‖ + (2 : ℝ)⁻¹ ^ k := by
      calc
        ‖∑ n ∈ Finset.range (M k), a k n • e n‖
            = ‖f k - (f k - ∑ n ∈ Finset.range (M k), a k n • e n)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖f k‖ + ‖f k - ∑ n ∈ Finset.range (M k), a k n • e n‖ := norm_sub_le _ _
        _ ≤ ‖f k‖ + (2 : ℝ)⁻¹ ^ k := by linarith [ha_dist k]
    exact hle1.trans (hle2 ▸ Real.rpow_le_rpow (norm_nonneg _) hnorm_le hq.le)
  let R : ℕ → ℝ := fun n => (2 / (μ.real (I n)) ^ (1 / p.toReal))
  have ha_bdd : ∀ n k : ℕ, |a k n| ≤ R n := by
    intro n k
    have h1 := ha_norm_sum k (n + 1)
    have h2 : |a k n| ^ p.toReal * μ.real (I n) ≤ (‖f k‖ + (2 : ℝ)⁻¹ ^ k) ^ p.toReal :=
      (Finset.single_le_sum (fun m _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (measure_I_real_pos m).le) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans h1
    have hfk : ‖f k‖ + (2 : ℝ)⁻¹ ^ k ≤ 2 := by
      have hpow : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith [(hf k).2]
    have h3 : |a k n| ^ p.toReal * μ.real (I n) ≤ (2 : ℝ) ^ p.toReal :=
      h2.trans (Real.rpow_le_rpow (by positivity) hfk hq.le)
    have h4 : |a k n| ^ p.toReal ≤ (2 : ℝ) ^ p.toReal / μ.real (I n) :=
      (le_div_iff₀ (measure_I_real_pos n)).mpr h3
    have h5 : (|a k n| ^ p.toReal) ^ (1 / p.toReal) ≤ ((2 : ℝ) ^ p.toReal / μ.real (I n)) ^ (1 / p.toReal) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h4 (by positivity)
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one] at h5
    refine h5.trans_eq ?_
    rw [Real.div_rpow (by positivity) (measure_I_real_pos n).le,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hq.ne', Real.rpow_one]
  have hcomp : IsCompact (Set.pi Set.univ fun n : ℕ => Set.Icc (-R n) (R n)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have ha_mem : ∀ k : ℕ, (fun n => a k n) ∈ Set.pi Set.univ fun n : ℕ => Set.Icc (-R n) (R n) := by
    intro k n _
    exact abs_le.mp (ha_bdd n k)
  obtain ⟨b, _, φ, hφ_mono, hφ_lim⟩ := hcomp.isSeqCompact ha_mem
  have hb_lim : ∀ n : ℕ, Tendsto (fun k => a (φ k) n) atTop (𝓝 (b n)) := fun n =>
    (tendsto_pi_nhds.mp hφ_lim) n
  have hb_norm_sum : ∀ N : ℕ, ∑ n ∈ Finset.range N, |b n| ^ p.toReal * μ.real (I n) ≤ 1 := by
    intro N
    have hlim : Tendsto (fun k => ∑ n ∈ Finset.range N, |a (φ k) n| ^ p.toReal * μ.real (I n))
        atTop (𝓝 (∑ n ∈ Finset.range N, |b n| ^ p.toReal * μ.real (I n))) := by
      refine tendsto_finsetSum _ fun n _ => ?_
      exact (((continuous_abs.rpow_const (fun _ => Or.inr hq.le)).tendsto (b n)).comp
        (hb_lim n)).mul_const _
    have hbound : Tendsto (fun k => (1 + (2 : ℝ)⁻¹ ^ (φ k)) ^ p.toReal) atTop (𝓝 ((1 + 0 : ℝ) ^ p.toReal)) := by
      refine ((continuous_id.rpow_const (fun _ => Or.inr hq.le)).tendsto _).comp ?_
      refine tendsto_const_nhds.add ?_
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp hφ_mono.tendsto_atTop
    have hle_ev : ∀ k, ∑ n ∈ Finset.range N, |a (φ k) n| ^ p.toReal * μ.real (I n) ≤
        (1 + (2 : ℝ)⁻¹ ^ (φ k)) ^ p.toReal := by
      intro k
      refine (ha_norm_sum (φ k) N).trans (Real.rpow_le_rpow (by positivity) ?_ hq.le)
      linarith [(hf (φ k)).2]
    have hres := le_of_tendsto_of_tendsto' hlim hbound hle_ev
    simpa using hres
  let S : ℕ → Lp ℝ p μ := fun N => ∑ n ∈ Finset.range N, b n • e n
  have hS_V : ∀ N, S N ∈ V := fun N =>
    Submodule.le_topologicalClosure V₀ (Submodule.sum_mem _ fun n _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))
  have hS_norm : ∀ N, ‖S N‖ ≤ 1 := by
    intro N
    have h1 : ‖S N‖ ^ p.toReal ≤ 1 ^ p.toReal := by
      rw [hnorm_formula, Real.one_rpow]
      exact hb_norm_sum N
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) zero_le_one hq).mp h1
  have hS_cauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hsum_b : Summable (fun n => |b n| ^ p.toReal * μ.real (I n)) :=
      summable_of_sum_range_le (fun n => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (measure_I_real_pos n).le) hb_norm_sum
    let T : ℕ → ℝ := fun N => ∑ n ∈ Finset.range N, |b n| ^ p.toReal * μ.real (I n)
    have hT_cauchy : CauchySeq T := hsum_b.hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hT_cauchy (ε ^ p.toReal) (Real.rpow_pos_of_pos hε _)
    have hle_case : ∀ m n, N₀ ≤ m → N₀ ≤ n → n ≤ m → dist (S m) (S n) < ε := by
      intro m n hm hn hmn
      have hdiff_eq : S m - S n = ∑ j ∈ Finset.Ico n m, b j • e j := by
        dsimp [S]
        rw [← Finset.sum_range_add_sum_Ico (fun j => b j • e j) hmn, add_sub_cancel_left]
      have hpow_eq : ‖S m - S n‖ ^ p.toReal = T m - T n := by
        rw [hdiff_eq, hnorm_formula]
        dsimp [T]
        rw [← Finset.sum_range_add_sum_Ico (fun j => |b j| ^ p.toReal * μ.real (I j)) hmn,
          add_sub_cancel_left]
      have hTm_ge : T n ≤ T m := by
        dsimp [T]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
          (fun _ _ _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (measure_I_real_pos _).le)
      have hdist_lt : T m - T n < ε ^ p.toReal := by
        have := hN₀ m hm n hn
        rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hTm_ge)] at this
      rw [dist_eq_norm]
      exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hq).mp (hpow_eq.symm ▸ hdist_lt)
    refine ⟨N₀, fun m hm n hn => ?_⟩
    by_cases hmn : n ≤ m
    · exact hle_case m n hm hn hmn
    · rw [dist_comm]
      exact hle_case n m hn hm (le_of_not_ge hmn)
  obtain ⟨g, hg_lim⟩ := cauchySeq_tendsto_of_complete hS_cauchy
  have hg_V : g ∈ V := hV_closed.mem_of_tendsto hg_lim (Eventually.of_forall hS_V)
  have hg_norm : ‖g‖ ≤ 1 :=
    le_of_tendsto ((continuous_norm.tendsto g).comp hg_lim) (Eventually.of_forall hS_norm)
  refine ⟨g, hg_V, hg_norm, φ, hφ_mono, ?_⟩
  rw [TendstoInMeasure]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  let δ' : ℝ≥0∞ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_ne_top : δ' ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  let δ_r : ℝ := (δ' / 5).toReal
  have hδ_pos : 0 < δ_r := by
    dsimp [δ_r]
    exact ENNReal.toReal_pos (ENNReal.div_pos hδ'_pos.ne' (by norm_num)).ne'
      (ENNReal.div_ne_top hδ'_ne_top (by norm_num))
  have hδ_le : ENNReal.ofReal δ_r ≤ δ' / 5 := by
    dsimp [δ_r]
    rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top hδ'_ne_top (by norm_num))]
  let ε' : ℝ≥0∞ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_ne_top : ε' ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  let ε_r : ℝ := (ε' / 4).toReal
  have hε4 : 0 < ε_r := by
    dsimp [ε_r]
    exact ENNReal.toReal_pos (ENNReal.div_pos hε'_pos.ne' (by norm_num)).ne'
      (ENNReal.div_ne_top hε'_ne_top (by norm_num))
  have hε_le : ENNReal.ofReal (4 * ε_r) ≤ ε := by
    dsimp [ε_r]
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal (ENNReal.div_ne_top hε'_ne_top (by norm_num))]
    have h4 : ENNReal.ofReal 4 = 4 := by norm_num
    rw [h4, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    exact min_le_left _ _
  have hpow2 : Tendsto (fun N : ℕ => (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hpow2) δ_r hδ_pos
  have hSN_lim : Tendsto (fun N => (‖S N - g‖ / ε_r) ^ p.toReal) atTop (𝓝 0) := by
    have hnorm_sub : Tendsto (fun N => ‖S N - g‖) atTop (𝓝 0) := by
      have hsub := tendsto_sub_nhds_zero_iff.mpr hg_lim
      have h0 := (continuous_norm.tendsto (0 : Lp ℝ p μ)).comp hsub
      simpa only [Function.comp_def, norm_zero] using h0
    have hdiv : Tendsto (fun N => ‖S N - g‖ / ε_r) atTop (𝓝 0) := by
      simpa only [zero_div] using hnorm_sub.div_const ε_r
    have hpow := ((continuous_id.rpow_const (fun _ => Or.inr hq.le)).tendsto 0).comp hdiv
    rw [Function.comp_def, id_eq, Real.zero_rpow hq.ne'] at hpow
    exact hpow
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hSN_lim) δ_r hδ_pos
  let N := max N₁ N₂
  have hN_pow : (2 : ℝ)⁻¹ ^ N ≤ δ_r := by
    have := hN₁ N (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this.le
  have hN_SN : (‖S N - g‖ / ε_r) ^ p.toReal ≤ δ_r := by
    have := hN₂ N (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this.le
  let err (k : ℕ) : Lp ℝ p μ := f (φ k) - ∑ n ∈ Finset.range (M (φ k)), a (φ k) n • e n
  have herr_lim : Tendsto (fun k => (‖err k‖ / ε_r) ^ p.toReal) atTop (𝓝 0) := by
    have herr_norm : Tendsto (fun k => ‖err k‖) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hpow2.comp hφ_mono.tendsto_atTop) (fun k => norm_nonneg _) (fun k => (ha_dist (φ k)).le)
    have hdiv : Tendsto (fun k => ‖err k‖ / ε_r) atTop (𝓝 0) := by
      simpa only [zero_div] using herr_norm.div_const ε_r
    have hpow := ((continuous_id.rpow_const (fun _ => Or.inr hq.le)).tendsto 0).comp hdiv
    rw [Function.comp_def, id_eq, Real.zero_rpow hq.ne'] at hpow
    exact hpow
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp herr_lim) δ_r hδ_pos
  let headDiff (k : ℕ) : Lp ℝ p μ := ∑ n ∈ Finset.range N, (a (φ k) n - b n) • e n
  have hhead_lim : Tendsto (fun k => (‖headDiff k‖ / ε_r) ^ p.toReal) atTop (𝓝 0) := by
    have hnorm_pow : Tendsto (fun k => ‖headDiff k‖ ^ p.toReal) atTop (𝓝 0) := by
      have heq : (fun k => ‖headDiff k‖ ^ p.toReal) =
          fun k => ∑ n ∈ Finset.range N, |a (φ k) n - b n| ^ p.toReal * μ.real (I n) := by
        ext k; exact hnorm_formula (Finset.range N) (fun n => a (φ k) n - b n)
      rw [heq]
      have h0 : ∑ n ∈ Finset.range N, |(0 : ℝ)| ^ p.toReal * μ.real (I n) = 0 := by
        simp [Real.zero_rpow hq.ne']
      rw [← h0]
      refine tendsto_finsetSum _ fun n _ => ?_
      have hsub : Tendsto (fun k => a (φ k) n - b n) atTop (𝓝 0) :=
        sub_self (b n) ▸ (hb_lim n).sub_const (b n)
      exact (((continuous_abs.rpow_const (fun _ => Or.inr hq.le)).tendsto 0).comp hsub).mul_const _
    have hnorm0 : Tendsto (fun k => ‖headDiff k‖) atTop (𝓝 0) := by
      have heq : (fun k => ‖headDiff k‖) = fun k => (‖headDiff k‖ ^ p.toReal) ^ (1 / p.toReal) := by
        ext k
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one]
      rw [heq]
      have hpow0 := ((continuous_id.rpow_const (fun _ => Or.inr (by positivity : (0 : ℝ) ≤ 1 / p.toReal))).tendsto 0).comp hnorm_pow
      rw [Function.comp_def, id_eq, Real.zero_rpow (by positivity : (1 / p.toReal) ≠ 0)] at hpow0
      exact hpow0
    have hdiv : Tendsto (fun k => ‖headDiff k‖ / ε_r) atTop (𝓝 0) := by
      simpa only [zero_div] using hnorm0.div_const ε_r
    have hpow := ((continuous_id.rpow_const (fun _ => Or.inr hq.le)).tendsto 0).comp hdiv
    rw [Function.comp_def, id_eq, Real.zero_rpow hq.ne'] at hpow
    exact hpow
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hhead_lim) δ_r hδ_pos
  refine ⟨max K₁ K₂, fun k hk => ?_⟩
  let h_k : Lp ℝ p μ := ∑ n ∈ Finset.range (M (φ k)), a (φ k) n • e n
  let L_k : ℕ := max N (M (φ k))
  let tail_k : Lp ℝ p μ := ∑ n ∈ Finset.Ico N L_k, a (φ k) n • e n
  have hh_split : h_k = ∑ n ∈ Finset.range N, a (φ k) n • e n + tail_k := by
    have h_eq : h_k = ∑ n ∈ Finset.range L_k, a (φ k) n • e n := by
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) ?_
      intro n _ hnM
      rw [Finset.mem_range, not_lt] at hnM
      simp [ha_zero (φ k) n hnM]
    rw [h_eq]
    exact (Finset.sum_range_add_sum_Ico (fun n => a (φ k) n • e n) (le_max_left N (M (φ k)))).symm
  have hdecomp : f (φ k) - g = err k + headDiff k + tail_k + (S N - g) := by
    have hsub1 : (∑ n ∈ Finset.range N, a (φ k) n • e n) - S N = headDiff k := by
      dsimp [S, headDiff]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      rw [sub_smul]
    calc
      f (φ k) - g = err k + (h_k - S N) + (S N - g) := by dsimp only [err, h_k]; abel
      _ = err k + ((∑ n ∈ Finset.range N, a (φ k) n • e n - S N) + tail_k) + (S N - g) := by
            rw [hh_split]; abel
      _ = err k + headDiff k + tail_k + (S N - g) := by rw [hsub1]; abel
  have hae_sub : (fun x => edist ((f (φ k)) x) (g x)) =ᵐ[μ]
      fun x => ENNReal.ofReal ‖(err k) x + (headDiff k) x + (tail_k) x + (S N - g) x‖ := by
    have h1 := Lp.coeFn_sub (f (φ k)) g
    have h2 := Lp.coeFn_add (err k + headDiff k + tail_k) (S N - g)
    have h3 := Lp.coeFn_add (err k + headDiff k) tail_k
    have h4 := Lp.coeFn_add (err k) (headDiff k)
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    rw [edist_dist, dist_eq_norm, ← Pi.sub_apply, ← hx1, hdecomp, hx2, Pi.add_apply, hx3,
      Pi.add_apply, hx4, Pi.add_apply]
  have htail_ae : ∀ᵐ x ∂μ, x ∉ ⋃ n ∈ Set.Ici N, I n → (tail_k) x = 0 := by
    filter_upwards [lp_sum_ae e he_ae (Finset.Ico N L_k) (a (φ k))] with x hx hx_not
    rw [hx]
    apply Finset.sum_eq_zero
    intro n hn
    have hxn : x ∉ I n := fun hxI => hx_not (Set.mem_iUnion₂.mpr ⟨n, (Finset.mem_Ico.mp hn).1, hxI⟩)
    exact Set.indicator_of_notMem hxn _
  have hset_ae : ∀ᵐ x ∂μ, ε ≤ edist ((f (φ k)) x) (g x) →
      x ∈ {x | ε_r ≤ ‖(err k) x‖} ∪ {x | ε_r ≤ ‖(headDiff k) x‖} ∪
        (⋃ n ∈ Set.Ici N, I n) ∪ {x | ε_r ≤ ‖(S N - g) x‖} := by
    filter_upwards [hae_sub, htail_ae] with x hdx htx hdist
    have hreal_dist : 4 * ε_r ≤ ‖(err k) x + (headDiff k) x + (tail_k) x + (S N - g) x‖ := by
      have hle := hε_le.trans (hdx ▸ hdist)
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hle
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    rcases hnot with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have ht0 : (tail_k) x = 0 := htx h3
    have hle : ‖(err k) x + (headDiff k) x + (tail_k) x + (S N - g) x‖ ≤
        ‖(err k) x‖ + ‖(headDiff k) x‖ + ‖(tail_k) x‖ + ‖(S N - g) x‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [ht0, norm_zero] at hle
    rw [ht0] at hreal_dist
    linarith
  have hmeas_ae : μ {x | ε ≤ edist ((f (φ k)) x) (g x)} ≤
      μ ({x | ε_r ≤ ‖(err k) x‖} ∪ {x | ε_r ≤ ‖(headDiff k) x‖} ∪
        (⋃ n ∈ Set.Ici N, I n) ∪ {x | ε_r ≤ ‖(S N - g) x‖}) :=
    measure_mono_ae hset_ae
  have hm1 : μ {x | ε_r ≤ ‖(err k) x‖} ≤ δ' / 5 := by
    refine (meas_ge_le_of_norm_lt hp1 hpTop (err k) hε4).trans ?_
    have hk1 := hK₁ k (le_trans (le_max_left _ _) hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk1
    exact (ENNReal.ofReal_le_ofReal hk1.le).trans hδ_le
  have hm2 : μ {x | ε_r ≤ ‖(headDiff k) x‖} ≤ δ' / 5 := by
    refine (meas_ge_le_of_norm_lt hp1 hpTop (headDiff k) hε4).trans ?_
    have hk2 := hK₂ k (le_trans (le_max_right _ _) hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk2
    exact (ENNReal.ofReal_le_ofReal hk2.le).trans hδ_le
  have hm3 : μ (⋃ n ∈ Set.Ici N, I n) ≤ δ' / 5 :=
    (measure_iUnion_ge N).trans ((ENNReal.ofReal_le_ofReal hN_pow).trans hδ_le)
  have hm4 : μ {x | ε_r ≤ ‖(S N - g) x‖} ≤ δ' / 5 :=
    (meas_ge_le_of_norm_lt hp1 hpTop (S N - g) hε4).trans
      ((ENNReal.ofReal_le_ofReal hN_SN).trans hδ_le)
  have hunion : μ ({x | ε_r ≤ ‖(err k) x‖} ∪ {x | ε_r ≤ ‖(headDiff k) x‖} ∪
      (⋃ n ∈ Set.Ici N, I n) ∪ {x | ε_r ≤ ‖(S N - g) x‖}) ≤
      μ {x | ε_r ≤ ‖(err k) x‖} + μ {x | ε_r ≤ ‖(headDiff k) x‖} +
        μ (⋃ n ∈ Set.Ici N, I n) + μ {x | ε_r ≤ ‖(S N - g) x‖} := by
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
  have hsum_le : μ {x | ε ≤ edist ((f (φ k)) x) (g x)} ≤
      δ' / 5 + δ' / 5 + δ' / 5 + δ' / 5 := by
    refine hmeas_ae.trans (hunion.trans ?_)
    exact add_le_add (add_le_add (add_le_add hm1 hm2) hm3) hm4
  have hlt_delta' : δ' / 5 + δ' / 5 + δ' / 5 + δ' / 5 < δ' := by
    rw [← ENNReal.ofReal_toReal hδ'_ne_top]
    have hreal : 0 < δ'.toReal := ENNReal.toReal_pos hδ'_pos.ne' hδ'_ne_top
    have h5 : (5 : ℝ≥0∞) = ENNReal.ofReal 5 := by norm_num
    rw [h5, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 5),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
  exact (lt_of_le_of_lt hsum_le (lt_of_lt_of_le hlt_delta' (min_le_left _ _))).le

end OMA.P_mo_363116

theorem OMA.solution : type_of% @OMA.S_mo_363116.main := OMA.P_mo_363116.main
