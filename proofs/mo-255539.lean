import OMAStatements.S_mo_255539
import Mathlib

open OMA.S_mo_255539
open MeasureTheory Filter Topology NNReal

private lemma cadlag_bounded {f : ℝ≥0 → ℝ} (hf : IsCadlag f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ≥0, t ≤ 1 → |f t| ≤ M := by
  have hcover : ∀ t : ℝ≥0, ∃ r : ℝ, 0 < r ∧ ∃ M_t : ℝ, ∀ s ∈ Metric.ball t r, |f s| ≤ M_t := by
    intro t
    have hrc : ∀ᶠ s in 𝓝[≥] t, |f s - f t| < 1 :=
      (hf t).1.tendsto.eventually (Metric.ball_mem_nhds (f t) one_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hrc
    obtain ⟨r₁, hr₁, hrc⟩ := hrc
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨r₁, hr₁, |f 0| + 1, fun s hs ↦ ?_⟩
      have h0 : (0 : ℝ≥0) ≤ s := zero_le
      have hst : |f s - f 0| < 1 := hrc hs h0
      linarith [abs_sub_abs_le_abs_sub (f s) (f 0)]
    · obtain ⟨l, hl⟩ := (hf t).2
      have hlc : ∀ᶠ s in 𝓝[<] t, |f s - l| < 1 :=
        hl.eventually (Metric.ball_mem_nhds l one_pos)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlc
      obtain ⟨r₂, hr₂, hlc⟩ := hlc
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, max (|f t| + 1) (|l| + 1), fun s hs ↦ ?_⟩
      rcases le_or_gt t s with hts | hst
      · have hs1 : dist s t < r₁ := (Metric.mem_ball.mp hs).trans_le (min_le_left _ _)
        have hdiff : |f s - f t| < 1 := hrc hs1 hts
        exact (by linarith [abs_sub_abs_le_abs_sub (f s) (f t)] : |f s| ≤ |f t| + 1).trans
          (le_max_left _ _)
      · have hs2 : dist s t < r₂ := (Metric.mem_ball.mp hs).trans_le (min_le_right _ _)
        have hdiff : |f s - l| < 1 := hlc hs2 hst
        exact (by linarith [abs_sub_abs_le_abs_sub (f s) l] : |f s| ≤ |l| + 1).trans
          (le_max_right _ _)
  choose r hr M_t hM using hcover
  have hcomp : IsCompact (Set.Icc (0 : ℝ≥0) 1) := isCompact_Icc
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover
    (fun t ↦ Metric.ball t (r t)) (fun _ ↦ Metric.isOpen_ball)
    (fun t _ ↦ Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hr t)⟩)
  refine ⟨max 0 (F.sup' ?_ M_t), le_max_left _ _, fun t ht ↦ ?_⟩
  · by_contra hne
    have hF0 : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hmem : (0 : ℝ≥0) ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨le_rfl, zero_le_one⟩
    have hmem' := hF hmem
    simp [hF0] at hmem'
  · have hmem := hF ⟨zero_le, ht⟩
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨u, huF, htu⟩ := hmem
    exact (hM u t htu).trans ((Finset.le_sup' M_t huF).trans (le_max_right _ _))

private lemma nhdsWithin_Iio_neBot_of_pos {t : ℝ≥0} (ht : 0 < t) : (𝓝[<] t).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  have ht' : (0 : ℝ) < (t : ℝ) := ht
  let d : ℝ := min (t : ℝ) ε / 2
  have hd_pos : 0 < d := half_pos (lt_min ht' hε)
  have hd_le_t : d ≤ (t : ℝ) := (half_le_self (lt_min ht' hε).le).trans (min_le_left _ _)
  let y : ℝ≥0 := ⟨(t : ℝ) - d, sub_nonneg.mpr hd_le_t⟩
  refine ⟨y, ?_, ?_⟩
  · change (t : ℝ) - d < (t : ℝ); linarith
  · rw [NNReal.dist_eq]
    change |(t : ℝ) - ((t : ℝ) - d)| < ε
    rw [show (t : ℝ) - ((t : ℝ) - d) = d by ring, abs_of_pos hd_pos]
    exact (half_lt_self (lt_min ht' hε)).trans_le (min_le_right _ _)

private lemma supJump_bddAbove {f : ℝ≥0 → ℝ} (hf : IsCadlag f) :
    BddAbove {r : ℝ | ∃ t : ℝ≥0, t ≤ 1 ∧ r = |f t - Function.leftLim f t|} := by
  obtain ⟨M, _, hM⟩ := cadlag_bounded hf
  refine ⟨max (2 * M) |f 0 - Function.leftLim f 0|, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  by_cases ht0 : t = 0
  · subst ht0; exact le_max_right _ _
  · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht0
    have : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot_of_pos ht_pos
    have hlt : Tendsto f (𝓝[<] t) (𝓝 (Function.leftLim f t)) := by
      obtain ⟨l, hl⟩ := (hf t).2
      have hll : Function.leftLim f t = l := leftLim_eq_of_tendsto hl
      rwa [hll]
    have hleM : |Function.leftLim f t| ≤ M := by
      have hev : ∀ᶠ s in 𝓝[<] t, |f s| ≤ M := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact hM s (hs.le.trans ht)
      exact le_of_tendsto (hlt.abs) hev
    have hft := hM t ht
    exact (abs_sub _ _ |>.trans (add_le_add hft hleM)).trans
      (by linarith [le_max_left (2 * M) |f 0 - Function.leftLim f 0|])

private lemma supJump_nonneg {f : ℝ≥0 → ℝ} (hf : IsCadlag f) : 0 ≤ supJump f :=
  (abs_nonneg _).trans (le_csSup (supJump_bddAbove hf) ⟨0, zero_le_one, rfl⟩)

private lemma modulus_bddAbove {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (δ : ℝ) :
    BddAbove {r : ℝ | ∃ s₁ s₂ : ℝ≥0, s₁ ≤ 1 ∧ s₂ ≤ 1 ∧ |(s₁ : ℝ) - (s₂ : ℝ)| < δ ∧
      r = |f s₁ - f s₂|} := by
  obtain ⟨M, _, hM⟩ := cadlag_bounded hf
  refine ⟨2 * M, ?_⟩
  rintro _ ⟨s₁, s₂, hs₁, hs₂, _, rfl⟩
  have h1 := hM s₁ hs₁
  have h2 := hM s₂ hs₂
  linarith [abs_sub (f s₁) (f s₂)]

private lemma modulus_nonneg {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ modulus f δ := by
  refine le_csSup (modulus_bddAbove hf δ) ?_
  exact ⟨0, 0, zero_le_one, zero_le_one, by simpa, by simp⟩

private lemma modulus_mono {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (h : δ₁ ≤ δ₂) :
    modulus f δ₁ ≤ modulus f δ₂ := by
  refine csSup_le ⟨0, ⟨0, 0, zero_le_one, zero_le_one, by simpa, by simp⟩⟩ ?_
  rintro r ⟨s₁, s₂, hs₁, hs₂, hdist, rfl⟩
  exact le_csSup (modulus_bddAbove hf δ₂) ⟨s₁, s₂, hs₁, hs₂, hdist.trans_le h, rfl⟩

private lemma cadlag_modulus_le {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ modulus f δ ≤ supJump f + ε := by
  have hcover : ∀ t : ℝ≥0, t ∈ Set.Icc (0 : ℝ≥0) 1 →
      ∃ r : ℝ, 0 < r ∧ ∀ s₁ ∈ Metric.ball t r, ∀ s₂ ∈ Metric.ball t r,
        |f s₁ - f s₂| ≤ supJump f + ε := by
    intro t ht
    have hrc : ∀ᶠ s in 𝓝[≥] t, |f s - f t| < ε / 2 :=
      (hf t).1.tendsto.eventually (Metric.ball_mem_nhds (f t) (half_pos hε))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hrc
    obtain ⟨r₁, hr₁, hrc⟩ := hrc
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨r₁, hr₁, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
      have h1 : |f s₁ - f 0| < ε / 2 := hrc hs₁ (zero_le : (0 : ℝ≥0) ≤ s₁)
      have h2 : |f s₂ - f 0| < ε / 2 := hrc hs₂ (zero_le : (0 : ℝ≥0) ≤ s₂)
      have hj0 := supJump_nonneg hf
      have h12 : |f s₁ - f s₂| < ε := by
        calc
          |f s₁ - f s₂| = |(f s₁ - f 0) - (f s₂ - f 0)| := by ring_nf
          _ ≤ |f s₁ - f 0| + |f s₂ - f 0| := abs_sub _ _
          _ < ε / 2 + ε / 2 := add_lt_add h1 h2
          _ = ε := add_halves ε
      linarith
    · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht0
      obtain ⟨l, hl⟩ := (hf t).2
      have : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot_of_pos ht_pos
      have hll : Function.leftLim f t = l := leftLim_eq_of_tendsto hl
      have hj : |f t - l| ≤ supJump f := by
        rw [← hll]
        exact le_csSup (supJump_bddAbove hf) ⟨t, ht.2, rfl⟩
      have hlc : ∀ᶠ s in 𝓝[<] t, |f s - l| < ε / 2 :=
        hl.eventually (Metric.ball_mem_nhds l (half_pos hε))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlc
      obtain ⟨r₂, hr₂, hlc⟩ := hlc
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
      have hpt : ∀ s ∈ Metric.ball t (min r₁ r₂),
          (t ≤ s → |f s - f t| < ε / 2) ∧ (s < t → |f s - l| < ε / 2) := by
        intro s hs
        refine ⟨fun hts ↦ hrc ((Metric.mem_ball.mp hs).trans_le (min_le_left _ _)) hts,
          fun hst ↦ hlc ((Metric.mem_ball.mp hs).trans_le (min_le_right _ _)) hst⟩
      rcases le_or_gt t s₁ with h1 | h1 <;> rcases le_or_gt t s₂ with h2 | h2
      · have a1 := (hpt s₁ hs₁).1 h1
        have a2 := (hpt s₂ hs₂).1 h2
        have h0 := supJump_nonneg hf
        calc
          |f s₁ - f s₂| ≤ |f s₁ - f t| + |f t - f s₂| := abs_sub_le _ _ _
          _ = |f s₁ - f t| + |f s₂ - f t| := by rw [abs_sub_comm (f t) (f s₂)]
          _ ≤ ε / 2 + ε / 2 := add_le_add a1.le a2.le
          _ ≤ supJump f + ε := by linarith
      · have a1 := (hpt s₁ hs₁).1 h1
        have a2 := (hpt s₂ hs₂).2 h2
        calc
          |f s₁ - f s₂| ≤ |f s₁ - f t| + |f t - l| + |l - f s₂| := by
            linarith [abs_sub_le (f s₁) (f t) (f s₂), abs_sub_le (f t) l (f s₂)]
          _ = |f s₁ - f t| + |f t - l| + |f s₂ - l| := by rw [abs_sub_comm l (f s₂)]
          _ ≤ ε / 2 + supJump f + ε / 2 := add_le_add (add_le_add a1.le hj) a2.le
          _ = supJump f + ε := by ring
      · have a1 := (hpt s₁ hs₁).2 h1
        have a2 := (hpt s₂ hs₂).1 h2
        calc
          |f s₁ - f s₂| ≤ |f s₁ - l| + |l - f t| + |f t - f s₂| := by
            linarith [abs_sub_le (f s₁) l (f s₂), abs_sub_le l (f t) (f s₂)]
          _ = |f s₁ - l| + |f t - l| + |f s₂ - f t| := by
            rw [abs_sub_comm l (f t), abs_sub_comm (f t) (f s₂)]
          _ ≤ ε / 2 + supJump f + ε / 2 := add_le_add (add_le_add a1.le hj) a2.le
          _ = supJump f + ε := by ring
      · have a1 := (hpt s₁ hs₁).2 h1
        have a2 := (hpt s₂ hs₂).2 h2
        have h0 := supJump_nonneg hf
        calc
          |f s₁ - f s₂| ≤ |f s₁ - l| + |l - f s₂| := abs_sub_le _ _ _
          _ = |f s₁ - l| + |f s₂ - l| := by rw [abs_sub_comm l (f s₂)]
          _ ≤ ε / 2 + ε / 2 := add_le_add a1.le a2.le
          _ ≤ supJump f + ε := by linarith
  choose! r hr hball using hcover
  have hcomp : IsCompact (Set.Icc (0 : ℝ≥0) 1) := isCompact_Icc
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover
    (fun (t : Set.Icc (0 : ℝ≥0) 1) ↦ Metric.ball t.1 (r t.1 / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun t ht ↦ Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (half_pos (hr t ht))⟩)
  have hF_ne : F.Nonempty := by
    by_contra hne
    have hF0 : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hmem := hF ⟨le_rfl, zero_le_one⟩
    simp [hF0] at hmem
  let δ : ℝ := F.inf' hF_ne (fun t ↦ r t.1 / 2)
  have hδ : 0 < δ := by
    simp only [δ, Finset.lt_inf'_iff]
    exact fun t _ ↦ half_pos (hr t.1 t.2)
  refine ⟨δ, hδ, csSup_le ⟨0, ⟨0, 0, zero_le_one, zero_le_one, by simpa, by simp⟩⟩ ?_⟩
  rintro _ ⟨s₁, s₂, hs₁, hs₂, hdist, rfl⟩
  have hmem := hF ⟨zero_le, hs₁⟩
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨⟨t, ht⟩, htF, hs₁_half⟩ := hmem
  have hδ_le : δ ≤ r t / 2 := Finset.inf'_le (fun u ↦ r u.1 / 2) htF
  have hs₁_ball : s₁ ∈ Metric.ball t (r t) :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hs₁_half).trans_le (half_le_self (hr t ht).le))
  have hs₂_dist : dist s₂ t < r t := by
    calc
      dist s₂ t ≤ dist s₂ s₁ + dist s₁ t := dist_triangle s₂ s₁ t
      _ < δ + r t / 2 := by
        have hd21 : dist s₂ s₁ < δ := by
          rw [NNReal.dist_eq, abs_sub_comm]
          exact hdist
        exact add_lt_add hd21 (Metric.mem_ball.mp hs₁_half)
      _ ≤ r t / 2 + r t / 2 := add_le_add hδ_le le_rfl
      _ = r t := add_halves _
  exact hball t ht s₁ hs₁_ball s₂ (Metric.mem_ball.mpr hs₂_dist)

private abbrev Q0 := {q : ℚ // 0 ≤ q ∧ q ≤ 1}

private noncomputable def ratToNN (q : Q0) : ℝ≥0 :=
  ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2.1⟩

private lemma ratToNN_le_one (q : Q0) : ratToNN q ≤ 1 := by
  change (q.1 : ℝ) ≤ (1 : ℝ)
  exact_mod_cast q.2.2

private lemma approx_rat_right {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (s : ℝ≥0) (hs : s ≤ 1)
    {η ε' : ℝ} (hη : 0 < η) (hε' : 0 < ε') :
    ∃ q : Q0, (s : ℝ) ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) < (s : ℝ) + ε' ∧
      |f (ratToNN q) - f s| < η := by
  by_cases hs1 : s = 1
  · subst hs1
    refine ⟨⟨1, zero_le_one, le_rfl⟩, by simp, by simp [hε'], ?_⟩
    have heq : ratToNN ⟨1, zero_le_one, le_rfl⟩ = 1 := by
      ext; change ((1 : ℚ) : ℝ) = (1 : ℝ); norm_num
    simpa [heq] using hη
  · have hs_lt : (s : ℝ) < 1 := lt_of_le_of_ne hs (fun h ↦ hs1 (NNReal.coe_injective h))
    have hrc : ∀ᶠ t in 𝓝[≥] s, |f t - f s| < η :=
      (hf s).1.tendsto.eventually (Metric.ball_mem_nhds (f s) hη)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hrc
    obtain ⟨δ₁, hδ₁, hrc⟩ := hrc
    let hi : ℝ := min 1 ((s : ℝ) + min ε' δ₁)
    have hlt : (s : ℝ) < hi := lt_min hs_lt (by linarith [lt_min hε' hδ₁])
    obtain ⟨q, hsq, hqhi⟩ := exists_rat_btwn hlt
    have hq_nn : 0 ≤ q := by
      have : (0 : ℝ) ≤ (q : ℝ) := (NNReal.coe_nonneg s).trans hsq.le
      exact Rat.cast_nonneg.mp this
    have hq_le1 : q ≤ 1 := by
      have : (q : ℝ) ≤ 1 := hqhi.le.trans (min_le_left _ _)
      exact Rat.cast_le.mp (by simpa using this)
    let q' : Q0 := ⟨q, hq_nn, hq_le1⟩
    refine ⟨q', hsq.le, ?_, ?_⟩
    · have h1 := hqhi.trans_le (min_le_right _ _)
      linarith [min_le_left ε' δ₁]
    · have hq_ge : s ≤ ratToNN q' := NNReal.coe_le_coe.mp hsq.le
      have hq_dist : dist (ratToNN q') s < δ₁ := by
        rw [NNReal.dist_eq]
        have hcoe : (ratToNN q' : ℝ) = (q : ℝ) := rfl
        rw [hcoe, abs_of_nonneg (sub_nonneg.mpr hsq.le)]
        have h1 := hqhi.trans_le (min_le_right _ _)
        linarith [min_le_right ε' δ₁]
      exact hrc hq_dist hq_ge

private lemma lt_modulus_iff {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {δ c : ℝ} (hδ : 0 < δ) :
    c < modulus f δ ↔
      ∃ q₁ q₂ : Q0, |(q₁.1 : ℝ) - (q₂.1 : ℝ)| < δ ∧ c < |f (ratToNN q₁) - f (ratToNN q₂)| := by
  constructor
  · intro hc
    have hne : {r : ℝ | ∃ s₁ s₂ : ℝ≥0, s₁ ≤ 1 ∧ s₂ ≤ 1 ∧ |(s₁ : ℝ) - (s₂ : ℝ)| < δ ∧
        r = |f s₁ - f s₂|}.Nonempty :=
      ⟨0, 0, 0, zero_le_one, zero_le_one, by simpa, by simp⟩
    obtain ⟨_, ⟨s₁, s₂, hs₁, hs₂, hdist, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne hc
    have hη : 0 < (|f s₁ - f s₂| - c) / 2 := half_pos (sub_pos.mpr hlt)
    have hε' : 0 < (δ - |(s₁ : ℝ) - (s₂ : ℝ)|) / 2 := half_pos (sub_pos.mpr hdist)
    obtain ⟨q₁, h1_ge, h1_lt, hf1⟩ := approx_rat_right hf s₁ hs₁ hη hε'
    obtain ⟨q₂, h2_ge, h2_lt, hf2⟩ := approx_rat_right hf s₂ hs₂ hη hε'
    refine ⟨q₁, q₂, ?_, ?_⟩
    · have hd1 : |(q₁.1 : ℝ) - (s₁ : ℝ)| < (δ - |(s₁ : ℝ) - (s₂ : ℝ)|) / 2 := by
        rw [abs_of_nonneg (sub_nonneg.mpr h1_ge)]
        linarith
      have hd2 : |(s₂ : ℝ) - (q₂.1 : ℝ)| < (δ - |(s₁ : ℝ) - (s₂ : ℝ)|) / 2 := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2_ge)]
        linarith
      calc
        |(q₁.1 : ℝ) - (q₂.1 : ℝ)|
            ≤ |(q₁.1 : ℝ) - (s₁ : ℝ)| + |(s₁ : ℝ) - (s₂ : ℝ)| + |(s₂ : ℝ) - (q₂.1 : ℝ)| := by
          linarith [abs_sub_le (q₁.1 : ℝ) (s₁ : ℝ) (q₂.1 : ℝ),
            abs_sub_le (s₁ : ℝ) (s₂ : ℝ) (q₂.1 : ℝ)]
        _ < δ := by linarith
    · rw [abs_sub_comm (f (ratToNN q₁)) (f s₁)] at hf1
      linarith [abs_sub_le (f s₁) (f (ratToNN q₁)) (f s₂),
        abs_sub_le (f (ratToNN q₁)) (f (ratToNN q₂)) (f s₂),
        abs_sub_comm (f (ratToNN q₂)) (f s₂)]
  · rintro ⟨q₁, q₂, hdist, hlt⟩
    refine lt_csSup_of_lt (modulus_bddAbove hf δ) ?_ hlt
    exact ⟨ratToNN q₁, ratToNN q₂, ratToNN_le_one q₁, ratToNN_le_one q₂, hdist, rfl⟩

private lemma measurable_modulus {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ≥0 → ℝ} (hmeas : ∀ t : ℝ≥0, Measurable fun ω ↦ Y ω t)
    (hcad : ∀ ω : Ω, IsCadlag (Y ω)) {δ : ℝ} (hδ : 0 < δ) :
    Measurable fun ω ↦ modulus (Y ω) δ := by
  refine measurable_of_Ioi fun c ↦ ?_
  have heq : (fun ω ↦ modulus (Y ω) δ) ⁻¹' Set.Ioi c =
      ⋃ (q₁ : Q0) (q₂ : Q0) (_ : |(q₁.1 : ℝ) - (q₂.1 : ℝ)| < δ),
        {ω | c < |Y ω (ratToNN q₁) - Y ω (ratToNN q₂)|} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact lt_modulus_iff (hcad ω) hδ
  rw [heq]
  refine MeasurableSet.iUnion fun q₁ ↦ MeasurableSet.iUnion fun q₂ ↦
    MeasurableSet.iUnion fun _ ↦ ?_
  exact measurableSet_lt measurable_const ((hmeas _).sub (hmeas _)).abs

theorem OMA.solution : type_of% @OMA.S_mo_255539.main := by
  intro Ω _ P _ X hmeas hcad hjump
  let E : ℕ → ℕ → ℕ → Set Ω :=
    fun n m k ↦ {ω | 2 / ((m : ℝ) + 1) ≤ modulus (X n ω) (1 / ((k : ℝ) + 1))}
  have hE_meas : ∀ n m k, MeasurableSet (E n m k) := by
    intro n m k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact measurableSet_le measurable_const
      (measurable_modulus (hmeas n) (hcad n) hk)
  have hE_anti : ∀ n m, Antitone (E n m) := by
    intro n m k₁ k₂ hk ω hω
    have hk1 : (0 : ℝ) < 1 / ((k₁ : ℝ) + 1) := by positivity
    have hk2 : (0 : ℝ) < 1 / ((k₂ : ℝ) + 1) := by positivity
    have hle : 1 / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) := by
      gcongr
    exact hω.trans (modulus_mono (hcad n ω) hk2 hle)
  have hE_inter : ∀ n m, (⋂ k, E n m k) ⊆ {ω | 1 / ((m : ℝ) + 1) ≤ supJump (X n ω)} := by
    intro n m ω hω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, E] at hω ⊢
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, hmod⟩ := cadlag_modulus_le (hcad n ω) hm
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h1 := hω k
    have h2 : modulus (X n ω) (1 / ((k : ℝ) + 1)) ≤ modulus (X n ω) δ :=
      modulus_mono (hcad n ω) hk_pos hk.le
    have hsplit : 2 / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by ring
    linarith
  have hk_choice : ∀ (n prev : ℕ), ∃ k : ℕ, prev < k ∧ n ≤ k ∧
      ∀ m ≤ n, P (E n m k) ≤ P {ω | 1 / ((m : ℝ) + 1) ≤ supJump (X n ω)} +
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n prev
    have hev : ∀ m : ℕ, ∃ K_m : ℕ, ∀ k ≥ K_m,
        P (E n m k) ≤ P (⋂ j, E n m j) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      intro m
      have htend : Tendsto (fun k ↦ P (E n m k)) atTop (𝓝 (P (⋂ j, E n m j))) :=
        tendsto_measure_iInter_atTop (fun k ↦ (hE_meas n m k).nullMeasurableSet) (hE_anti n m)
          ⟨0, measure_ne_top P _⟩
      have hlt : P (⋂ j, E n m j) < P (⋂ j, E n m j) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        refine ENNReal.lt_add_right (measure_ne_top P _) ?_
        simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        positivity
      exact (htend.eventually_lt_const hlt).exists_forall_of_atTop.imp fun K hK k hk ↦ (hK k hk).le
    choose K hK using hev
    refine ⟨max (max prev n + 1) ((Finset.range (n + 1)).sup K),
      by omega, by omega, fun m hm ↦ ?_⟩
    have hm' : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
    have hk_ge : K m ≤ max (max prev n + 1) ((Finset.range (n + 1)).sup K) :=
      (Finset.le_sup hm').trans (le_max_right _ _)
    exact (hK m _ hk_ge).trans (add_le_add (measure_mono (hE_inter n m)) le_rfl)
  let k_seq : ℕ → ℕ :=
    Nat.rec (Classical.choose (hk_choice 0 0))
      (fun n prev ↦ Classical.choose (hk_choice (n + 1) prev))
  have hk_strict : StrictMono k_seq := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    exact (Classical.choose_spec (hk_choice (n + 1) (k_seq n))).1
  have hk_ge_n : ∀ n, n ≤ k_seq n := by
    intro n
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact (Classical.choose_spec (hk_choice (n + 1) (k_seq n))).2.1
  have hk_bound : ∀ n m, m ≤ n →
      P (E n m (k_seq n)) ≤ P {ω | 1 / ((m : ℝ) + 1) ≤ supJump (X n ω)} +
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n m hm
    cases n with
    | zero => exact (Classical.choose_spec (hk_choice 0 0)).2.2 m hm
    | succ n => exact (Classical.choose_spec (hk_choice (n + 1) (k_seq n))).2.2 m hm
  let h : ℕ → ℝ := fun n ↦ 1 / ((Nat.cast (k_seq n) : ℝ) + 1)
  refine ⟨h, fun n ↦ by positivity, ?_, ?_, ?_⟩
  · intro n₁ n₂ hlt
    dsimp only [h]
    gcongr
    exact hk_strict hlt
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ by positivity) fun n ↦ ?_
    dsimp only [h]
    gcongr
    exact hk_ge_n n
  · rw [tendstoInMeasure_iff_norm]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    have hm_le : 2 / ((m : ℝ) + 1) ≤ ε := by
      have : 1 / ((m : ℝ) + 1) < ε / 2 := hm
      have hmul : 2 / ((m : ℝ) + 1) = 2 * (1 / ((m : ℝ) + 1)) := by ring
      linarith
    have hsub : ∀ n ≥ m, {ω | ε ≤ ‖modulus (X n ω) (h n) - 0‖} ⊆ E n m (k_seq n) := by
      intro n _ ω hω
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, E] at hω ⊢
      have hpos : (0 : ℝ) < h n := by positivity
      rw [abs_of_nonneg (modulus_nonneg (hcad n ω) hpos)] at hω
      exact hm_le.trans hω
    have hjump_m := (tendstoInMeasure_iff_norm.mp hjump) (1 / ((m : ℝ) + 1)) (by positivity)
    have hjump_eq : (fun n ↦ P {ω | 1 / ((m : ℝ) + 1) ≤ ‖supJump (X n ω) - 0‖}) =
        (fun n ↦ P {ω | 1 / ((m : ℝ) + 1) ≤ supJump (X n ω)}) := by
      ext n
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs,
        abs_of_nonneg (supJump_nonneg (hcad n ω))]
    rw [hjump_eq] at hjump_m
    have h_err : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    have h_sum : Tendsto (fun n ↦ P {ω | 1 / ((m : ℝ) + 1) ≤ supJump (X n ω)} +
        ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hjump_m.add h_err
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sum
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (measure_mono (hsub n hn)).trans (hk_bound n m hn)
