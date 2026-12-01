import OMAStatements.S_mo_354045
import Mathlib

open OMA.S_mo_354045 Set Filter Topology
open scoped ContDiff

private noncomputable def aFun (x : ℝ) : ℝ :=
  expNegInvGlue x * expNegInvGlue (1 - x)

private noncomputable def bFun (ε x : ℝ) : ℝ :=
  expNegInvGlue (x - ε) * expNegInvGlue (1 - x)

private lemma contDiff_aFun {n : ℕ∞} : ContDiff ℝ n aFun :=
  expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

private lemma contDiff_bFun {n : ℕ∞} (ε : ℝ) : ContDiff ℝ n (bFun ε) :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

private lemma bFun_eq_aFun_of_not_mem (ε : ℝ) (hε : 0 < ε) (x : ℝ)
    (hx : x ∉ Set.Icc (0 : ℝ) 1) : bFun ε x = aFun x := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hlt | hgt
  · have h1 : expNegInvGlue x = 0 := expNegInvGlue.zero_of_nonpos hlt.le
    have h2 : expNegInvGlue (x - ε) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
    simp [aFun, bFun, h1, h2]
  · have h3 : expNegInvGlue (1 - x) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
    simp [aFun, bFun, h3]

private lemma mulKernel_aFun_subset_bFun (ε : ℝ) (hε : 0 < ε) :
    mulKernel aFun ⊆ mulKernel (bFun ε) := by
  intro f ⟨hf, haf⟩
  refine ⟨hf, fun x => ?_⟩
  by_cases h1 : x ≤ ε
  · have h0 : expNegInvGlue (x - ε) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
    simp [bFun, h0]
  · by_cases h2 : 1 ≤ x
    · have h0 : expNegInvGlue (1 - x) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
      simp [bFun, h0]
    · push Not at h1 h2
      have ha : 0 < aFun x :=
        mul_pos (expNegInvGlue.pos_of_pos (by linarith)) (expNegInvGlue.pos_of_pos (by linarith))
      have hfx : f x = 0 := by
        have := haf x
        exact (mul_eq_zero.mp this).resolve_left ha.ne'
      simp [hfx]

private lemma mulKernel_aFun_ne_bFun (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    mulKernel aFun ≠ mulKernel (bFun ε) := by
  intro heq
  let φ : ContDiffBump (ε / 2) := ⟨ε / 6, ε / 3, by linarith, by linarith⟩
  have hmemB : (φ : ℝ → ℝ) ∈ mulKernel (bFun ε) := by
    refine ⟨φ.contDiff, fun x => ?_⟩
    by_cases hx : x ≤ ε
    · have h0 : expNegInvGlue (x - ε) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
      simp [bFun, h0]
    · push Not at hx
      have hdist : φ.rOut ≤ dist x (ε / 2) := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        change ε / 3 ≤ x - ε / 2
        linarith
      simp [φ.zero_of_le_dist hdist]
  have hmemA : (φ : ℝ → ℝ) ∈ mulKernel aFun := heq ▸ hmemB
  have h0 := hmemA.2 (ε / 2)
  have hφ : φ (ε / 2) = 1 :=
    φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
  have ha : 0 < aFun (ε / 2) :=
    mul_pos (expNegInvGlue.pos_of_pos (by linarith)) (expNegInvGlue.pos_of_pos (by linarith))
  rw [hφ, mul_one] at h0
  linarith

private lemma exists_bound_g (p : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ j ≤ p, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv j (fun y : ℝ => expNegInvGlue (1 - y)) x| ≤ M := by
  induction p with
  | zero =>
    have hg0 : ContDiff ℝ (0 : ℕ) (fun y : ℝ => expNegInvGlue (1 - y)) :=
      expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
    have hcont : ContinuousOn (iteratedDeriv 0 (fun y : ℝ => expNegInvGlue (1 - y)))
        (Set.Icc (0 : ℝ) 1) :=
      (hg0.continuous_iteratedDeriv' 0).continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max C 0 + 1, by positivity, fun j hj x hx => ?_⟩
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    have := hC x hx
    rw [Real.norm_eq_abs] at this
    linarith [le_max_left C 0]
  | succ p ih =>
    obtain ⟨M, hM, hMb⟩ := ih
    have hgp : ContDiff ℝ ((p + 1 : ℕ) : ℕ∞) (fun y : ℝ => expNegInvGlue (1 - y)) :=
      expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
    have hcont : ContinuousOn (iteratedDeriv (p + 1) (fun y : ℝ => expNegInvGlue (1 - y)))
        (Set.Icc (0 : ℝ) 1) :=
      (hgp.continuous_iteratedDeriv' (p + 1)).continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max M (max C 0 + 1), lt_of_lt_of_le hM (le_max_left _ _), fun j hj x hx => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact le_trans (hMb j (Nat.lt_succ_iff.mp hlt) x hx) (le_max_left _ _)
    · have := hC x hx
      rw [Real.norm_eq_abs] at this
      exact le_trans (by linarith [le_max_left C 0]) (le_max_right _ _)

private lemma exists_unif_eps (p : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ i ≤ p, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv i expNegInvGlue (x - ε) - iteratedDeriv i expNegInvGlue x| < η := by
  have hstep : ∀ i : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      |u - v| < r → |iteratedDeriv i expNegInvGlue u - iteratedDeriv i expNegInvGlue v| < η := by
    intro i
    have hi : ContDiff ℝ (i : ℕ∞) expNegInvGlue := expNegInvGlue.contDiff
    have huc : UniformContinuousOn (iteratedDeriv i expNegInvGlue) (Set.Icc (-1 : ℝ) 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (hi.continuous_iteratedDeriv' i).continuousOn
    obtain ⟨r, hr, hru⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
    refine ⟨r, hr, fun u hu v hv huv => ?_⟩
    simpa [Real.dist_eq] using hru u hu v hv (by simpa [Real.dist_eq] using huv)
  have hcomb : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ i ≤ n, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      ∀ v ∈ Set.Icc (-1 : ℝ) 1, |u - v| < r →
      |iteratedDeriv i expNegInvGlue u - iteratedDeriv i expNegInvGlue v| < η := by
    intro n
    induction n with
    | zero =>
      obtain ⟨r, hr, hru⟩ := hstep 0
      refine ⟨r, hr, fun i hi => ?_⟩
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      exact hru
    | succ n ih =>
      obtain ⟨r1, hr1, hru1⟩ := ih
      obtain ⟨r2, hr2, hru2⟩ := hstep (n + 1)
      refine ⟨min r1 r2, lt_min hr1 hr2, fun i hi u hu v hv huv => ?_⟩
      rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · exact hru1 i (Nat.lt_succ_iff.mp hlt) u hu v hv (lt_of_lt_of_le huv (min_le_left _ _))
      · exact hru2 u hu v hv (lt_of_lt_of_le huv (min_le_right _ _))
  obtain ⟨r, hr, hru⟩ := hcomb p
  refine ⟨min (r / 2) (1 / 2), lt_min (by linarith) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun i hi x hx => ?_⟩
  set ε := min (r / 2) (1 / 2)
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεr : ε < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hu : x - ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hv : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hdiff : |(x - ε) - x| < r := by
    rw [show (x - ε) - x = -ε by ring, abs_neg, abs_of_pos hε0]
    exact hεr
  exact hru i hi (x - ε) hu x hv hdiff

private lemma deriv_close_on_Icc (p : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ k ≤ p, ∀ x : ℝ,
      |iteratedDeriv k (bFun ε) x - iteratedDeriv k aFun x| < δ := by
  obtain ⟨M, hM, hMb⟩ := exists_bound_g p
  set η : ℝ := δ / (2 * (2 : ℝ) ^ p * M)
  have hη : 0 < η := by positivity
  obtain ⟨ε, hε0, hε1, hεu⟩ := exists_unif_eps p η hη
  refine ⟨ε, hε0, hε1, fun k hk x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · let g : ℝ → ℝ := fun y => expNegInvGlue (1 - y)
    let d : ℝ → ℝ := fun y => expNegInvGlue (y - ε) - expNegInvGlue y
    have hg : ContDiff ℝ (k : ℕ∞) g :=
      expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
    have hd : ContDiff ℝ (k : ℕ∞) d :=
      (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).sub expNegInvGlue.contDiff
    have hsub : bFun ε - aFun = d * g := by
      ext y
      simp [bFun, aFun, d, g, sub_mul]
    have h1 : iteratedDeriv k (bFun ε) x - iteratedDeriv k aFun x =
        iteratedDeriv k (bFun ε - aFun) x := by
      rw [iteratedDeriv_sub ((contDiff_bFun (n := (k : ℕ∞)) ε).contDiffAt)
        ((contDiff_aFun (n := (k : ℕ∞))).contDiffAt)]
    rw [h1, hsub, iteratedDeriv_mul hd.contDiffAt hg.contDiffAt]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        |(k.choose i : ℝ) * iteratedDeriv i d x * iteratedDeriv (k - i) g x| ≤
          (k.choose i : ℝ) * η * M := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hip : i ≤ p := le_trans hik hk
      have hkip : k - i ≤ p := le_trans (Nat.sub_le k i) hk
      have hdi : iteratedDeriv i d x =
          iteratedDeriv i expNegInvGlue (x - ε) - iteratedDeriv i expNegInvGlue x := by
        have htr : ContDiff ℝ (i : ℕ∞) (fun y : ℝ => expNegInvGlue (y - ε)) :=
          expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
        have he : ContDiff ℝ (i : ℕ∞) expNegInvGlue := expNegInvGlue.contDiff
        have hsub' : d = (fun y => expNegInvGlue (y - ε)) - expNegInvGlue := rfl
        rw [hsub', iteratedDeriv_sub htr.contDiffAt he.contDiffAt,
          iteratedDeriv_comp_sub_const]
      have h1i : |iteratedDeriv i d x| ≤ η := by
        rw [hdi]
        exact (hεu i hip x hx).le
      have h2i : |iteratedDeriv (k - i) g x| ≤ M := hMb (k - i) hkip x hx
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hmul1 : (k.choose i : ℝ) * |iteratedDeriv i d x| ≤ (k.choose i : ℝ) * η :=
        mul_le_mul_of_nonneg_left h1i (Nat.cast_nonneg _)
      exact le_trans (mul_le_mul_of_nonneg_left h2i (by positivity))
        (mul_le_mul_of_nonneg_right hmul1 hM.le)
    calc
      |∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * iteratedDeriv i d x * iteratedDeriv (k - i) g x|
        ≤ ∑ i ∈ Finset.range (k + 1),
            |(k.choose i : ℝ) * iteratedDeriv i d x * iteratedDeriv (k - i) g x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * η * M :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (η * M) := by
          rw [Finset.sum_mul]
          congr 1; ext i; ring
      _ = (2 : ℝ) ^ k * (η * M) := by
          rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (2 : ℝ) ^ p * (η * M) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_right₀ (by norm_num) hk
      _ = δ / 2 := by
          simp only [η]
          field_simp
      _ < δ := by linarith
  · have hev : bFun ε =ᶠ[𝓝 x] aFun := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
      exact bFun_eq_aFun_of_not_mem ε hε0 y hy
    rw [hev.iteratedDeriv_eq, sub_self, abs_zero]
    exact hδ

theorem OMA.solution : type_of% @OMA.S_mo_354045.main := by
  refine ⟨aFun, contDiff_aFun, fun p δ hδ => ?_⟩
  obtain ⟨ε, hε0, hε1, hclose⟩ := deriv_close_on_Icc p δ hδ
  exact ⟨bFun ε, contDiff_bFun ε, bFun_eq_aFun_of_not_mem ε hε0, hclose,
    mulKernel_aFun_subset_bFun ε hε0, mulKernel_aFun_ne_bFun ε hε0 hε1⟩
