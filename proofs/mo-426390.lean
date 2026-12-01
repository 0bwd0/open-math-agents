import OMAStatements.S_mo_426390
import Mathlib

open Filter Topology MeasureTheory OMA.S_mo_426390
open scoped ENNReal

noncomputable section

private def staySet {E Ω : Type*} (X : ℝ → Ω → E) (x₀ : E) (s : ℝ) : Set Ω :=
  { ω | ∀ t ∈ Set.Icc 0 s, X t ω = x₀ }

private lemma staySet_eq_rat {E Ω : Type*} [MetricSpace E]
    (X : ℝ → Ω → E) (x₀ : E)
    (hrc : ∀ ω : Ω, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t)
    {s : ℝ} (hs : 0 ≤ s) :
    staySet X x₀ s =
      { ω | (∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ s → X (q : ℝ) ω = x₀) ∧ X s ω = x₀ } := by
  ext ω
  constructor
  · intro h
    exact ⟨fun q hq0 hqs => h q ⟨hq0, hqs⟩, h s ⟨hs, le_rfl⟩⟩
  · rintro ⟨hq, hxs⟩ t ⟨ht0, hts⟩
    rcases eq_or_lt_of_le hts with rfl | hlt
    · exact hxs
    · by_contra hne
      have hopen : IsOpen ({x₀}ᶜ : Set E) := isClosed_singleton.isOpen_compl
      have hcont := (hrc ω t ht0).tendsto (hopen.mem_nhds hne)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hcont
      obtain ⟨r, htr, hrlt⟩ := exists_rat_btwn (lt_min hlt (lt_add_of_pos_right t hδ))
      have hr0 : 0 ≤ (r : ℝ) := ht0.trans htr.le
      have hrs : (r : ℝ) ≤ s := (hrlt.trans_le (min_le_left _ _)).le
      have hrdist : (r : ℝ) ∈ Metric.ball t δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr htr)]
        linarith [hrlt.trans_le (min_le_right _ _)]
      exact (hball ⟨hrdist, htr.le⟩) (hq r hr0 hrs)

private lemma measurableSet_staySet {E Ω : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace Ω]
    (X : ℝ → Ω → E) (x₀ : E)
    (hmeas : ∀ t : ℝ, 0 ≤ t → Measurable (X t))
    (hrc : ∀ ω : Ω, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t)
    {s : ℝ} (hs : 0 ≤ s) :
    MeasurableSet (staySet X x₀ s) := by
  rw [staySet_eq_rat X x₀ hrc hs]
  have h1 : MeasurableSet { ω | ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ s → X (q : ℝ) ω = x₀ } := by
    have : { ω | ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ s → X (q : ℝ) ω = x₀ } =
        ⋂ (q : { q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ s }), { ω | X (q.1 : ℝ) ω = x₀ } := by
      ext ω; simp
    rw [this]
    refine MeasurableSet.iInter fun q => ?_
    exact (hmeas (q.1 : ℝ) q.2.1) (measurableSet_singleton x₀)
  exact h1.inter ((hmeas s hs) (measurableSet_singleton x₀))

private lemma exitTime_eq_zero_iff {E Ω : Type*} [MetricSpace E]
    (X : ℝ → Ω → E) (x₀ : E)
    (hrc : ∀ ω : Ω, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t)
    (ω : Ω) :
    exitTime X x₀ ω = 0 ↔
      ∀ n : ℕ, ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) < 1 / ((n : ℝ) + 1) ∧ X (q : ℝ) ω ≠ x₀ := by
  constructor
  · intro hexit n
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by positivity
    rw [exitTime] at hexit
    change sInf (ENNReal.ofReal '' {t | 0 ≤ t ∧ X t ω ≠ x₀}) = (⊥ : ℝ≥0∞) at hexit
    rw [sInf_eq_bot] at hexit
    obtain ⟨y, hyS, hylt⟩ := hexit (ENNReal.ofReal (1 / ((n : ℝ) + 1))) hpos
    rcases hyS with ⟨t, ⟨ht0, hne⟩, rfl⟩
    have htlt : t < 1 / ((n : ℝ) + 1) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hylt
    have hopen : IsOpen ({x₀}ᶜ : Set E) := isClosed_singleton.isOpen_compl
    have hcont := (hrc ω t ht0).tendsto (hopen.mem_nhds hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hcont
    obtain ⟨r, htr, hrlt⟩ := exists_rat_btwn (lt_min htlt (lt_add_of_pos_right t hδ))
    refine ⟨r, ht0.trans htr.le, hrlt.trans_le (min_le_left _ _), ?_⟩
    have hrdist : (r : ℝ) ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr htr)]
      linarith [hrlt.trans_le (min_le_right _ _)]
    exact hball ⟨hrdist, htr.le⟩
  · intro hq
    rw [exitTime, ← le_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    rcases eq_or_ne ε ⊤ with rfl | hεtop
    · exact le_top
    · have hεpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hεpos
      obtain ⟨q, hq0, hqlt, hne⟩ := hq n
      have hqmem : ENNReal.ofReal (q : ℝ) ∈ ENNReal.ofReal '' { t : ℝ | 0 ≤ t ∧ X t ω ≠ x₀ } :=
        ⟨q, ⟨hq0, hne⟩, rfl⟩
      have hle : (q : ℝ) ≤ ε.toReal := by
        have h1 : 1 / ((n : ℝ) + 1) < ε.toReal := by simpa [one_div] using hn
        exact (hqlt.trans h1).le
      exact (sInf_le hqmem).trans ((ENNReal.ofReal_le_ofReal hle).trans (ENNReal.ofReal_toReal hεtop).le)

private lemma measurableSet_exitTime_eq_zero {E Ω : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace Ω]
    (X : ℝ → Ω → E) (x₀ : E)
    (hmeas : ∀ t : ℝ, 0 ≤ t → Measurable (X t))
    (hrc : ∀ ω : Ω, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t) :
    MeasurableSet { ω | exitTime X x₀ ω = 0 } := by
  have heq : { ω | exitTime X x₀ ω = 0 } =
      ⋂ n : ℕ, ⋃ q : { q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < 1 / ((n : ℝ) + 1) },
        { ω | X (q.1 : ℝ) ω ≠ x₀ } := by
    ext ω
    simp [exitTime_eq_zero_iff X x₀ hrc, and_assoc]
  rw [heq]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_
  exact (hmeas (q.1 : ℝ) q.2.1) (measurableSet_singleton x₀).compl

private lemma exitTime_ne_zero_eq_iUnion {E Ω : Type*} [MetricSpace E]
    (X : ℝ → Ω → E) (x₀ : E)
    (hrc : ∀ ω : Ω, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t) :
    { ω | exitTime X x₀ ω ≠ 0 } = ⋃ n : ℕ, staySet X x₀ (1 / ((n : ℝ) + 1)) := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro hne
    rw [ne_eq, exitTime_eq_zero_iff X x₀ hrc] at hne
    push_neg at hne
    obtain ⟨n, hn⟩ := hne
    refine ⟨n + 1, ?_⟩
    have hs : (0 : ℝ) ≤ 1 / (((n + 1 : ℕ) : ℝ) + 1) := by positivity
    rw [staySet_eq_rat X x₀ hrc hs]
    have hlt : 1 / (((n + 1 : ℕ) : ℝ) + 1) < 1 / ((n : ℝ) + 1) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      push_cast; linarith
    refine ⟨fun q hq0 hqs => hn q hq0 (hqs.trans_lt hlt), ?_⟩
    let q₀ : ℚ := 1 / ((n : ℚ) + 2)
    have hq₀_eq : (q₀ : ℝ) = 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast [q₀]; ring
    rw [← hq₀_eq]
    exact hn q₀ (by rw [hq₀_eq]; positivity) (by rw [hq₀_eq]; exact hlt)
  · rintro ⟨n, hmem⟩
    have hle : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ exitTime X x₀ ω := by
      apply le_sInf
      rintro y ⟨t, ⟨ht0, hne⟩, rfl⟩
      apply ENNReal.ofReal_le_ofReal
      by_contra! htlt
      exact hne (hmem t ⟨ht0, htlt.le⟩)
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by positivity
    exact (hpos.trans_le hle).ne'

private lemma staySet_add_measure {E Ω : Type*} [MetricSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℝ → Ω → E) (x₀ : E)
    (hrc : ∀ ω : Ω, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t)
    (hmarkov : ∀ s : ℝ, 0 ≤ s → ∀ I J : Set ℝ,
      I ⊆ Set.Icc 0 s → s ∈ I → I.Countable → J ⊆ Set.Ici 0 → J.Countable →
      μ ({ ω | ∀ u ∈ I, X u ω = x₀ } ∩ { ω | ∀ v ∈ J, X (s + v) ω = x₀ }) =
        μ { ω | ∀ u ∈ I, X u ω = x₀ } * μ { ω | ∀ v ∈ J, X v ω = x₀ })
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    μ (staySet X x₀ (s + t)) = μ (staySet X x₀ s) * μ (staySet X x₀ t) := by
  let I : Set ℝ := { u | (0 ≤ u ∧ u ≤ s ∧ ∃ q : ℚ, (q : ℝ) = u) ∨ u = s }
  let J : Set ℝ := { v | (0 ≤ v ∧ v ≤ t ∧ ∃ q : ℚ, (q : ℝ) = v) ∨ v = t }
  have hIsub : I ⊆ Set.Icc 0 s := by
    rintro u (⟨hu0, hus, _⟩ | rfl)
    · exact ⟨hu0, hus⟩
    · exact ⟨hs, le_rfl⟩
  have hsI : s ∈ I := Or.inr rfl
  have hIcount : I.Countable := by
    have h1 : ({ u : ℝ | 0 ≤ u ∧ u ≤ s ∧ ∃ q : ℚ, (q : ℝ) = u }).Countable :=
      (Set.countable_range (fun q : ℚ => (q : ℝ))).mono fun u ⟨_, _, hq⟩ => hq
    exact h1.union (Set.countable_singleton s)
  have hJsub : J ⊆ Set.Ici 0 := by
    rintro v (⟨hv0, _, _⟩ | rfl)
    · exact hv0
    · exact ht
  have hJcount : J.Countable := by
    have h1 : ({ v : ℝ | 0 ≤ v ∧ v ≤ t ∧ ∃ q : ℚ, (q : ℝ) = v }).Countable :=
      (Set.countable_range (fun q : ℚ => (q : ℝ))).mono fun v ⟨_, _, hq⟩ => hq
    exact h1.union (Set.countable_singleton t)
  have hIs : { ω | ∀ u ∈ I, X u ω = x₀ } = staySet X x₀ s := by
    rw [staySet_eq_rat X x₀ hrc hs]
    ext ω
    simp only [Set.mem_setOf_eq, I]
    constructor
    · intro h
      exact ⟨fun q hq0 hqs => h q (Or.inl ⟨hq0, hqs, q, rfl⟩), h s (Or.inr rfl)⟩
    · rintro ⟨hq, hxs⟩ u (⟨hu0, hus, q, rfl⟩ | rfl)
      · exact hq q hu0 hus
      · exact hxs
  have hJt : { ω | ∀ v ∈ J, X v ω = x₀ } = staySet X x₀ t := by
    rw [staySet_eq_rat X x₀ hrc ht]
    ext ω
    simp only [Set.mem_setOf_eq, J]
    constructor
    · intro h
      exact ⟨fun q hq0 hqt => h q (Or.inl ⟨hq0, hqt, q, rfl⟩), h t (Or.inr rfl)⟩
    · rintro ⟨hq, hxt⟩ v (⟨hv0, hvt, q, rfl⟩ | rfl)
      · exact hq q hv0 hvt
      · exact hxt
  have hIJ : { ω | ∀ u ∈ I, X u ω = x₀ } ∩ { ω | ∀ v ∈ J, X (s + v) ω = x₀ } =
      staySet X x₀ (s + t) := by
    ext ω
    constructor
    · rintro ⟨h1, h2⟩ u ⟨hu0, hust⟩
      rw [hIs] at h1
      rcases le_or_gt u s with hus | hsu
      · exact h1 u ⟨hu0, hus⟩
      · rcases eq_or_lt_of_le hust with rfl | hult
        · simpa using h2 t (Or.inr rfl)
        · by_contra hne
          have hopen : IsOpen ({x₀}ᶜ : Set E) := isClosed_singleton.isOpen_compl
          have hcont := (hrc ω u (hs.trans hsu.le)).tendsto (hopen.mem_nhds hne)
          obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hcont
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
            (lt_min (sub_lt_iff_lt_add'.mpr hult) (lt_add_of_pos_right (u - s) hδ))
          have hq0 : 0 ≤ (q : ℝ) := by linarith
          have hqt : (q : ℝ) ≤ t := (hq2.trans_le (min_le_left _ _)).le
          have hqJ : (q : ℝ) ∈ J := Or.inl ⟨hq0, hqt, q, rfl⟩
          have hsq_ge : s + (q : ℝ) ∈ Set.Ici u := by
            change u ≤ s + q; linarith
          have hsq_dist : s + (q : ℝ) ∈ Metric.ball u δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
            linarith [hq2.trans_le (min_le_right _ _)]
          exact (hball ⟨hsq_dist, hsq_ge⟩) (h2 q hqJ)
    · intro h
      refine ⟨?_, ?_⟩
      · intro u hu
        have := hIsub hu
        exact h u ⟨this.1, this.2.trans (le_add_of_nonneg_right ht)⟩
      · intro v hv
        have hv0 := hJsub hv
        have hvt : v ≤ t := by
          rcases hv with ⟨_, hvt, _⟩ | rfl
          · exact hvt
          · exact le_rfl
        exact h (s + v) ⟨add_nonneg hs hv0, add_le_add le_rfl hvt⟩
  rw [← hIJ, ← hIs, ← hJt]
  exact hmarkov s hs I J hIsub hsI hIcount hJsub hJcount

private lemma cauchy_exp_of_antitone_mul (g : ℝ → ℝ)
    (hg0 : g 0 = 1)
    (hgb : ∀ s : ℝ, 0 ≤ s → 0 ≤ g s ∧ g s ≤ 1)
    (hgadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → g (s + t) = g s * g t)
    (hganti : ∀ s t : ℝ, 0 ≤ s → s ≤ t → g t ≤ g s)
    (hpos : ∃ s₀ : ℝ, 0 < s₀ ∧ 0 < g s₀) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ t : ℝ, 0 ≤ t → g t = Real.exp (-q * t) := by
  obtain ⟨s₀, hs₀, hgs₀⟩ := hpos
  have hgpos : ∀ t : ℝ, 0 ≤ t → 0 < g t := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (t / s₀)
    have htn : t ≤ (n : ℝ) * s₀ := by
      have := (div_lt_iff₀ hs₀).mp hn
      linarith
    have hgn : ∀ k : ℕ, 0 < g ((k : ℝ) * s₀) := by
      intro k
      induction k with
      | zero => simp [hg0]
      | succ k ih =>
        have : ((k + 1 : ℕ) : ℝ) * s₀ = (k : ℝ) * s₀ + s₀ := by push_cast; ring
        rw [this, hgadd _ _ (mul_nonneg (Nat.cast_nonneg k) hs₀.le) hs₀.le]
        exact mul_pos ih hgs₀
    exact (hgn n).trans_le (hganti t ((n : ℝ) * s₀) ht htn)
  let φ : ℝ → ℝ := fun t => -Real.log (g t)
  have hφ0 : φ 0 = 0 := by simp [φ, hg0]
  have hφ_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t := by
    intro t ht
    simp only [φ, neg_nonneg]
    exact Real.log_nonpos (hgpos t ht).le (hgb t ht).2
  have hφ_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → φ (s + t) = φ s + φ t := by
    intro s t hs ht
    simp only [φ]
    rw [hgadd s t hs ht, Real.log_mul (hgpos s hs).ne' (hgpos t ht).ne']
    ring
  have hφ_mono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → φ s ≤ φ t := by
    intro s t hs hst
    simp only [φ, neg_le_neg_iff]
    exact Real.log_le_log (hgpos t (hs.trans hst)) (hganti s t hs hst)
  have hφ_nsmul : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → φ ((n : ℝ) * t) = (n : ℝ) * φ t := by
    intro n t ht
    induction n with
    | zero => simp [hφ0]
    | succ n ih =>
      have : ((n + 1 : ℕ) : ℝ) * t = (n : ℝ) * t + t := by push_cast; ring
      rw [this, hφ_add _ _ (mul_nonneg (Nat.cast_nonneg n) ht) ht, ih]
      push_cast; ring
  have hφ_rat : ∀ m n : ℕ, 0 < n → φ ((m : ℝ) / n) = ((m : ℝ) / n) * φ 1 := by
    intro m n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h1 : (n : ℝ) * φ ((m : ℝ) / n) = φ ((n : ℝ) * ((m : ℝ) / n)) :=
      (hφ_nsmul n ((m : ℝ) / n) (by positivity)).symm
    have h2 : (n : ℝ) * ((m : ℝ) / n) = (m : ℝ) * 1 := by field_simp
    rw [h2, hφ_nsmul m 1 zero_le_one] at h1
    calc φ ((m : ℝ) / n) = ((n : ℝ) * φ ((m : ℝ) / n)) / n := by field_simp
      _ = ((m : ℝ) * φ 1) / n := by rw [h1]
      _ = ((m : ℝ) / n) * φ 1 := by ring
  refine ⟨φ 1, hφ_nonneg 1 zero_le_one, fun t ht => ?_⟩
  have hφt : φ t = t * φ 1 := by
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / (φ 1 + 1) by
      exact div_pos hε (add_pos_of_nonneg_of_pos (hφ_nonneg 1 zero_le_one) zero_lt_one))
    let n' : ℕ := n + 1
    have hn' : (0 : ℝ) < n' := by positivity
    let m : ℕ := Nat.floor ((n' : ℝ) * t)
    have hm1 : (m : ℝ) ≤ (n' : ℝ) * t := Nat.floor_le (mul_nonneg hn'.le ht)
    have hm2 : (n' : ℝ) * t < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : (m : ℝ) / n' ≤ t := (div_le_iff₀ hn').mpr (by linarith)
    have hlt : t ≤ ((m + 1 : ℕ) : ℝ) / n' := by
      rw [le_div_iff₀ hn']; push_cast; linarith
    have hlow : ((m : ℝ) / n') * φ 1 ≤ φ t := by
      rw [← hφ_rat m n' (Nat.succ_pos n)]
      exact hφ_mono _ _ (by positivity) hle
    have hhigh : φ t ≤ (((m + 1 : ℕ) : ℝ) / n') * φ 1 := by
      rw [← hφ_rat (m + 1) n' (Nat.succ_pos n)]
      exact hφ_mono _ _ ht hlt
    have hbound : (1 / (n' : ℝ)) * φ 1 ≤ ε := by
      have h1n : (1 : ℝ) / n' < ε / (φ 1 + 1) := by simpa [n', one_div] using hn
      have hφ1 : 0 ≤ φ 1 := hφ_nonneg 1 zero_le_one
      calc (1 / (n' : ℝ)) * φ 1 ≤ (ε / (φ 1 + 1)) * φ 1 :=
            mul_le_mul_of_nonneg_right h1n.le hφ1
        _ ≤ (ε / (φ 1 + 1)) * (φ 1 + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
              (div_pos hε (by linarith)).le
        _ = ε := by field_simp [show φ 1 + 1 ≠ 0 by linarith]
    rw [Real.dist_eq, abs_le]
    have hleft : ((m : ℝ) / n') * φ 1 ≤ t * φ 1 :=
      mul_le_mul_of_nonneg_right hle (hφ_nonneg 1 zero_le_one)
    have hright : t * φ 1 ≤ (((m + 1 : ℕ) : ℝ) / n') * φ 1 :=
      mul_le_mul_of_nonneg_right hlt (hφ_nonneg 1 zero_le_one)
    have hstep : (((m + 1 : ℕ) : ℝ) / n') * φ 1 - ((m : ℝ) / n') * φ 1 = (1 / (n' : ℝ)) * φ 1 := by
      push_cast; ring
    constructor <;> linarith
  have : Real.log (g t) = -(φ 1 * t) := by
    rw [← neg_neg (Real.log (g t))]
    change -φ t = -(φ 1 * t)
    rw [hφt]; ring
  rw [← Real.exp_log (hgpos t ht), this]
  ring_nf

private lemma generator_bounded_of_not_inst {E Ω : Type*} [MetricSpace E] [CompactSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x₀ : E) (P : ℝ → C(E, ℝ) →L[ℝ] C(E, ℝ)) (X : ℝ → Ω → E)
    (hmeas : ∀ t : ℝ, 0 ≤ t → Measurable (X t))
    (hstart : ∀ᵐ ω ∂μ, X 0 ω = x₀)
    (hrc : ∀ ω : Ω, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t)
    (hsemigroup : ∀ t : ℝ, 0 ≤ t → ∀ f : C(E, ℝ), ∫ ω, f (X t ω) ∂μ = P t f x₀)
    (hmarkov : ∀ s : ℝ, 0 ≤ s → ∀ I J : Set ℝ,
      I ⊆ Set.Icc 0 s → s ∈ I → I.Countable → J ⊆ Set.Ici 0 → J.Countable →
      μ ({ ω | ∀ u ∈ I, X u ω = x₀ } ∩ { ω | ∀ v ∈ J, X (s + v) ω = x₀ }) =
        μ { ω | ∀ u ∈ I, X u ω = x₀ } * μ { ω | ∀ v ∈ J, X v ω = x₀ })
    (hnot : μ { ω | exitTime X x₀ ω = 0 } ≠ 1) :
    ∃ C : ℝ, ∀ f g : C(E, ℝ), IsGeneratorValue P f g → |g x₀| ≤ C * ‖f‖ := by
  have hmeas0 := measurableSet_exitTime_eq_zero X x₀ hmeas hrc
  have hne0_pos : 0 < μ { ω | exitTime X x₀ ω ≠ 0 } := by
    by_contra! hle
    have hzero : μ { ω | exitTime X x₀ ω ≠ 0 } = 0 := nonpos_iff_eq_zero.mp hle
    have hcomp : { ω | exitTime X x₀ ω = 0 }ᶜ = { ω | exitTime X x₀ ω ≠ 0 } := rfl
    have h1 : μ { ω | exitTime X x₀ ω = 0 } = 1 := by
      have := prob_compl_eq_one_sub (μ := μ) hmeas0
      rw [hcomp, hzero] at this
      exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp this.symm)
    exact hnot h1
  rw [exitTime_ne_zero_eq_iUnion X x₀ hrc] at hne0_pos
  have hex_n : ∃ n : ℕ, 0 < μ (staySet X x₀ (1 / ((n : ℝ) + 1))) := by
    by_contra! hall
    have hzero : μ (⋃ n : ℕ, staySet X x₀ (1 / ((n : ℝ) + 1))) = 0 :=
      measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (hall n)
    exact hne0_pos.ne' hzero
  obtain ⟨n₀, hn₀⟩ := hex_n
  let g : ℝ → ℝ := fun s => (μ (staySet X x₀ s)).toReal
  have hg0 : g 0 = 1 := by
    have hstay0 : staySet X x₀ 0 =ᵐ[μ] Set.univ := by
      filter_upwards [hstart] with ω hω
      exact propext ⟨fun _ => trivial, fun _ t ht => by rw [le_antisymm ht.2 ht.1]; exact hω⟩
    simp [g, measure_congr hstay0]
  have hgb : ∀ s : ℝ, 0 ≤ s → 0 ≤ g s ∧ g s ≤ 1 := fun s _ =>
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩
  have hgadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → g (s + t) = g s * g t := by
    intro s t hs ht
    simp only [g, staySet_add_measure μ X x₀ hrc hmarkov hs ht, ENNReal.toReal_mul]
  have hganti : ∀ s t : ℝ, 0 ≤ s → s ≤ t → g t ≤ g s := by
    intro s t _ hst
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    apply measure_mono
    intro ω hω u ⟨hu0, hus⟩
    exact hω u ⟨hu0, hus.trans hst⟩
  have hpos : ∃ s₀ : ℝ, 0 < s₀ ∧ 0 < g s₀ := by
    refine ⟨1 / ((n₀ : ℝ) + 1), by positivity, ?_⟩
    exact ENNReal.toReal_pos hn₀.ne' (measure_ne_top μ _)
  obtain ⟨q, hq0, hqexp⟩ := cauchy_exp_of_antitone_mul g hg0 hgb hgadd hganti hpos
  refine ⟨2 * q, fun f gf hgen => ?_⟩
  have hbound_t : ∀ t : ℝ, 0 < t → |P t f x₀ - f x₀| ≤ 2 * q * t * ‖f‖ := by
    intro t ht
    have hint_f : Integrable (fun ω => f (X t ω)) μ := by
      refine Integrable.of_bound ((f.continuous.measurable.comp (hmeas t ht.le)).aestronglyMeasurable) ‖f‖ ?_
      filter_upwards with ω
      exact f.norm_coe_le_norm (X t ω)
    have hint_c : Integrable (fun _ : Ω => f x₀) μ := integrable_const (f x₀)
    have heq_int : P t f x₀ - f x₀ = ∫ ω, (f (X t ω) - f x₀) ∂μ := by
      rw [← hsemigroup t ht.le f, integral_sub hint_f hint_c, integral_const, smul_eq_mul,
        measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
    rw [heq_int]
    have hm_stay : MeasurableSet (staySet X x₀ t) := measurableSet_staySet X x₀ hmeas hrc ht.le
    have hsplit : ∫ ω, (f (X t ω) - f x₀) ∂μ =
        ∫ ω in staySet X x₀ t, (f (X t ω) - f x₀) ∂μ +
          ∫ ω in (staySet X x₀ t)ᶜ, (f (X t ω) - f x₀) ∂μ :=
      (integral_add_compl hm_stay (hint_f.sub hint_c)).symm
    have hzero_stay : ∫ ω in staySet X x₀ t, (f (X t ω) - f x₀) ∂μ = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro ω hω
      rw [hω t ⟨ht.le, le_rfl⟩, sub_self]
    rw [hsplit, hzero_stay, zero_add]
    have hnorm_le : ‖∫ ω in (staySet X x₀ t)ᶜ, (f (X t ω) - f x₀) ∂μ‖ ≤
        (2 * ‖f‖) * (μ (staySet X x₀ t)ᶜ).toReal := by
      refine norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) ?_
      intro ω _
      calc ‖f (X t ω) - f x₀‖ ≤ ‖f (X t ω)‖ + ‖f x₀‖ := norm_sub_le _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
        _ = 2 * ‖f‖ := (two_mul ‖f‖).symm
    have hcompl : (μ (staySet X x₀ t)ᶜ).toReal = 1 - g t := by
      rw [prob_compl_eq_one_sub hm_stay, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
      simp [g]
    have hexp_le : 1 - g t ≤ q * t := by
      rw [hqexp t ht.le]
      linarith [Real.add_one_le_exp (-q * t)]
    calc |∫ ω in (staySet X x₀ t)ᶜ, (f (X t ω) - f x₀) ∂μ|
        = ‖∫ ω in (staySet X x₀ t)ᶜ, (f (X t ω) - f x₀) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ (2 * ‖f‖) * (1 - g t) := by rw [← hcompl]; exact hnorm_le
      _ ≤ (2 * ‖f‖) * (q * t) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 2 * q * t * ‖f‖ := by ring
  have htend : Tendsto (fun t : ℝ => |t⁻¹ * (P t f x₀ - f x₀)|) (𝓝[>] 0) (𝓝 |gf x₀|) := by
    have heval : Continuous (fun h : C(E, ℝ) => h x₀) := ContinuousEvalConst.continuous_eval_const x₀
    have h1 := (heval.tendsto gf).comp hgen
    change Tendsto (fun t : ℝ => t⁻¹ * (P t f x₀ - f x₀)) (𝓝[>] 0) (𝓝 (gf x₀)) at h1
    exact continuous_abs.continuousAt.tendsto.comp h1
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htpos : 0 < t := ht
  rw [abs_mul, abs_inv, abs_of_pos htpos, inv_mul_le_iff₀ htpos]
  calc |P t f x₀ - f x₀| ≤ 2 * q * t * ‖f‖ := hbound_t t htpos
    _ = t * (2 * q * ‖f‖) := by ring

private lemma semigroup_bound_of_generator_bound {E : Type*} [MetricSpace E] [CompactSpace E]
    (x₀ : E) (P : ℝ → C(E, ℝ) →L[ℝ] C(E, ℝ))
    (hzero : P 0 = ContinuousLinearMap.id ℝ C(E, ℝ))
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = (P s).comp (P t))
    (hcontr : ∀ t : ℝ, 0 ≤ t → ∀ f : C(E, ℝ), ‖P t f‖ ≤ ‖f‖)
    (hsc : ∀ f : C(E, ℝ), Tendsto (fun t : ℝ => P t f) (𝓝[≥] 0) (𝓝 f))
    (hdense : Dense { f : C(E, ℝ) | ∃ g, IsGeneratorValue P f g })
    {C : ℝ} (hC0 : 0 ≤ C)
    (hgen_bd : ∀ f g : C(E, ℝ), IsGeneratorValue P f g → |g x₀| ≤ C * ‖f‖) :
    ∀ f : C(E, ℝ), ∀ t : ℝ, 0 ≤ t → |P t f x₀ - f x₀| ≤ C * ‖f‖ * t := by
  have hgen_dense : ∀ f gf : C(E, ℝ), IsGeneratorValue P f gf →
      ∀ t : ℝ, 0 ≤ t → |P t f x₀ - f x₀| ≤ C * ‖f‖ * t := by
    intro f gf hgen t ht
    rcases eq_or_lt_of_le ht with rfl | htpos
    · simp [hzero]
    · let φ : ℝ → ℝ := fun u => P u f x₀
      have heval : Continuous (fun h : C(E, ℝ) => h x₀) := ContinuousEvalConst.continuous_eval_const x₀
      have hφ_cont : ContinuousOn φ (Set.Icc 0 t) := by
        intro s hs
        have hright : ContinuousWithinAt φ (Set.Ici s) s := by
          rw [ContinuousWithinAt]
          have hsub : Tendsto (fun u => u - s) (𝓝[≥] s) (𝓝[≥] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, ?_⟩
            · have := (continuous_id.sub (continuous_const (y := s))).tendsto s
              change Tendsto (fun u : ℝ => u - s) (𝓝 s) (𝓝 (s - s)) at this
              simpa [sub_self] using this.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with u hu
              exact sub_nonneg.mpr (Set.mem_Ici.mp hu)
          have hcomp := ((P s).continuous.tendsto f |>.comp (hsc f)).comp hsub
          have heval2 := (heval.tendsto (P s f)).comp hcomp
          refine heval2.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with u hu
          have hu0 : 0 ≤ u - s := sub_nonneg.mpr hu
          have hadd_u : s + (u - s) = u := by ring
          dsimp [φ]
          rw [← hadd_u, hadd s (u - s) hs.1 hu0]
          simp [add_sub_cancel]
        rcases eq_or_lt_of_le hs.1 with rfl | hspos
        · exact hright.mono (fun u hu => hu.1)
        · have hleft : ContinuousWithinAt φ (Set.Icc 0 s) s := by
            rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
            intro ε hε
            have hsc0 := hsc f
            rw [Metric.tendsto_nhdsWithin_nhds] at hsc0
            obtain ⟨δ, hδ, hball⟩ := hsc0 ε hε
            refine ⟨min δ s, lt_min hδ hspos, fun u hu hdist => ?_⟩
            have hus : u ≤ s := hu.2
            have hu0 : 0 ≤ u := hu.1
            have hsu0 : 0 ≤ s - u := sub_nonneg.mpr hus
            have hsu_dist : dist (s - u) 0 < δ := by
              rw [Real.dist_eq, sub_zero, abs_of_nonneg hsu0]
              rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hsu0] at hdist
              exact lt_of_lt_of_le hdist (min_le_left _ _)
            have hP_dist : ‖P (s - u) f - f‖ < ε := by
              simpa [dist_eq_norm] using hball hsu0 hsu_dist
            have heq : P s f - P u f = P u (P (s - u) f - f) := by
              have hsu : u + (s - u) = s := by ring
              rw [map_sub, ← ContinuousLinearMap.comp_apply, ← hadd u (s - u) hu0 hsu0, hsu]
            calc dist (φ u) (φ s) = ‖P s f x₀ - P u f x₀‖ := by
                  rw [Real.dist_eq, abs_sub_comm]; rfl
              _ ≤ ‖P s f - P u f‖ := (P s f - P u f).norm_coe_le_norm x₀
              _ = ‖P u (P (s - u) f - f)‖ := by rw [heq]
              _ ≤ ‖P (s - u) f - f‖ := hcontr u hu0 _
              _ < ε := hP_dist
          have hunion : Set.Icc 0 t ⊆ Set.Icc 0 s ∪ Set.Ici s := fun u hu =>
            (le_total u s).imp (fun hus => ⟨hu.1, hus⟩) (fun hsu => hsu)
          exact (hleft.union hright).mono hunion
      have hP_gen : ∀ s : ℝ, 0 ≤ s → IsGeneratorValue P (P s f) (P s gf) := by
        intro s hs
        rw [IsGeneratorValue]
        have hcomp := (P s).continuous.tendsto gf |>.comp hgen
        refine hcomp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        have hh0 : 0 ≤ h := le_of_lt hh
        have hadd_hs : h + s = s + h := add_comm h s
        dsimp only [Function.comp_def]
        rw [map_smul, map_sub, ← ContinuousLinearMap.comp_apply, ← hadd s h hs hh0,
          ← hadd_hs, hadd h s hh0 hs, ContinuousLinearMap.comp_apply]
      have hφ_deriv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt φ (P s gf x₀) (Set.Ici s) s := by
        intro s hs
        have hIci_diff : Set.Ici s \ {s} = Set.Ioi s := by
          ext x; simp [lt_iff_le_and_ne]
        rw [hasDerivWithinAt_iff_tendsto_slope, hIci_diff]
        have hsub : Tendsto (fun u => u - s) (𝓝[>] s) (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have := (continuous_id.sub (continuous_const (y := s))).tendsto s
            change Tendsto (fun u : ℝ => u - s) (𝓝 s) (𝓝 (s - s)) at this
            simpa [sub_self] using this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with u hu
            exact sub_pos.mpr (Set.mem_Ioi.mp hu)
        have h1 := ((heval.tendsto (P s gf)).comp (hP_gen s hs.1)).comp hsub
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hsu : s < u := hu
        have hsu0 : 0 ≤ u - s := sub_nonneg.mpr hsu.le
        have hadd_su : s + (u - s) = u := by ring
        simp only [Function.comp_def, slope_def_field, φ]
        rw [← ContinuousLinearMap.comp_apply, ← hadd (u - s) s hsu0 hs.1, sub_add_cancel]
        simp [smul_eq_mul, div_eq_inv_mul]
      have hφ_bd : ∀ s ∈ Set.Ico 0 t, ‖P s gf x₀‖ ≤ C * ‖f‖ := by
        intro s hs
        rw [Real.norm_eq_abs]
        calc |P s gf x₀| ≤ C * ‖P s f‖ := hgen_bd (P s f) (P s gf) (hP_gen s hs.1)
          _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_left (hcontr s hs.1 f) hC0
      have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment hφ_cont hφ_deriv hφ_bd t ⟨htpos.le, le_rfl⟩
      simpa [φ, hzero, Real.norm_eq_abs, sub_zero] using hmvt
  intro f t ht
  have hcont_lhs : Continuous (fun f : C(E, ℝ) => |P t f x₀ - f x₀|) := by
    have heval : Continuous (fun h : C(E, ℝ) => h x₀) := ContinuousEvalConst.continuous_eval_const x₀
    exact continuous_abs.comp ((heval.comp (P t).continuous).sub heval)
  have hcont_rhs : Continuous (fun f : C(E, ℝ) => C * ‖f‖ * t) :=
    (continuous_const.mul continuous_norm).mul continuous_const
  have hmem : f ∈ closure { f : C(E, ℝ) | ∃ g, IsGeneratorValue P f g } := by
    rw [hdense.closure_eq]
    exact Set.mem_univ f
  exact closure_minimal
    (fun f h => by rcases h with ⟨gf, hgf⟩; exact hgen_dense f gf hgf t ht)
    (isClosed_le hcont_lhs hcont_rhs) hmem

private lemma prob_stay_at_time_ge {E Ω : Type*} [MetricSpace E] [CompactSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x₀ : E) (P : ℝ → C(E, ℝ) →L[ℝ] C(E, ℝ)) (X : ℝ → Ω → E)
    (hmeas : ∀ t : ℝ, 0 ≤ t → Measurable (X t))
    (hsemigroup : ∀ t : ℝ, 0 ≤ t → ∀ f : C(E, ℝ), ∫ ω, f (X t ω) ∂μ = P t f x₀)
    {C : ℝ} (hC0 : 0 ≤ C) (hbd : ∀ f : C(E, ℝ), ∀ t : ℝ, 0 ≤ t → |P t f x₀ - f x₀| ≤ C * ‖f‖ * t)
    {t : ℝ} (ht : 0 ≤ t) :
    1 - C * t ≤ (μ { ω | X t ω = x₀ }).toReal := by
  let fn : ℕ → C(E, ℝ) := fun n =>
    ContinuousMap.mk (fun y => max 0 (1 - ((n : ℝ) + 1) * dist y x₀)) (by fun_prop)
  have hfn_norm : ∀ n, ‖fn n‖ ≤ 1 := by
    intro n
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    apply max_le zero_le_one
    have : 0 ≤ ((n : ℝ) + 1) * dist y x₀ := mul_nonneg (by positivity) dist_nonneg
    linarith
  have hfn_at : ∀ n, fn n x₀ = 1 := fun n => by simp [fn]
  have hfn_ge : ∀ n, 1 - C * t ≤ ∫ ω, fn n (X t ω) ∂μ := by
    intro n
    rw [hsemigroup t ht (fn n)]
    have h1 := hbd (fn n) t ht
    rw [hfn_at n] at h1
    have h2 : |P t (fn n) x₀ - 1| ≤ C * t := by
      calc |P t (fn n) x₀ - 1| ≤ C * ‖fn n‖ * t := h1
        _ ≤ C * 1 * t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfn_norm n) hC0) ht
        _ = C * t := by ring
    linarith [(abs_le.mp h2).1]
  classical
  let ind : Ω → ℝ := fun ω => if X t ω = x₀ then 1 else 0
  have hlim : ∀ ω, Tendsto (fun n => fn n (X t ω)) atTop (𝓝 (ind ω)) := by
    intro ω
    by_cases hω : X t ω = x₀
    · simp [ind, hω, hfn_at]
    · simp only [ind, hω, ↓reduceIte]
      have hd : 0 < dist (X t ω) x₀ := dist_pos.mpr hω
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / dist (X t ω) x₀)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have h1 : 1 < ((n : ℝ) + 1) * dist (X t ω) x₀ := by
        have hlt : 1 / dist (X t ω) x₀ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
        exact (div_lt_iff₀ hd).mp hlt
      dsimp [fn]
      exact max_eq_left (by linarith)
  have htend : Tendsto (fun n => ∫ ω, fn n (X t ω) ∂μ) atTop (𝓝 (∫ ω, ind ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_
      (Eventually.of_forall hlim)
    · intro n
      exact ((fn n).continuous.measurable.comp (hmeas t ht)).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun ω => ?_
      exact (fn n).norm_coe_le_norm (X t ω) |>.trans (hfn_norm n)
  have hint_ind : ∫ ω, ind ω ∂μ = (μ { ω | X t ω = x₀ }).toReal := by
    have hm : MeasurableSet { ω | X t ω = x₀ } := (hmeas t ht) (measurableSet_singleton x₀)
    have hind_eq : ind = Set.indicator { ω | X t ω = x₀ } (fun _ => (1 : ℝ)) := by
      ext ω; simp [ind, Set.indicator]
    rw [hind_eq, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  rw [← hint_ind]
  exact ge_of_tendsto htend (Eventually.of_forall hfn_ge)

private lemma bernoulli_prod_sub {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i : Fin n, a i ≤ ∏ i : Fin n, (1 - a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have ih' := ih (fun i => a i.castSucc) (fun i => ha i.castSucc)
    have hprod_nonneg : 0 ≤ ∏ i : Fin n, (1 - a i.castSucc) :=
      Finset.prod_nonneg fun i _ => sub_nonneg.mpr (ha i.castSucc).2
    have hlast : 0 ≤ 1 - a (Fin.last n) := sub_nonneg.mpr (ha (Fin.last n)).2
    have hlast0 : 0 ≤ a (Fin.last n) := (ha (Fin.last n)).1
    calc 1 - (∑ i : Fin n, a i.castSucc + a (Fin.last n))
        = (1 - ∑ i : Fin n, a i.castSucc) - a (Fin.last n) := by ring
      _ ≤ (1 - ∑ i : Fin n, a i.castSucc) * (1 - a (Fin.last n)) := by
          have : 1 - ∑ i : Fin n, a i.castSucc ≤ 1 := by
            have : 0 ≤ ∑ i : Fin n, a i.castSucc := Finset.sum_nonneg fun i _ => (ha i.castSucc).1
            linarith
          nlinarith
      _ ≤ (∏ i : Fin n, (1 - a i.castSucc)) * (1 - a (Fin.last n)) :=
          mul_le_mul_of_nonneg_right ih' hlast

private lemma finite_stay_prod {E Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℝ → Ω → E) (x₀ : E)
    (hstart : ∀ᵐ ω ∂μ, X 0 ω = x₀)
    (hmarkov : ∀ s : ℝ, 0 ≤ s → ∀ I J : Set ℝ,
      I ⊆ Set.Icc 0 s → s ∈ I → I.Countable → J ⊆ Set.Ici 0 → J.Countable →
      μ ({ ω | ∀ u ∈ I, X u ω = x₀ } ∩ { ω | ∀ v ∈ J, X (s + v) ω = x₀ }) =
        μ { ω | ∀ u ∈ I, X u ω = x₀ } * μ { ω | ∀ v ∈ J, X v ω = x₀ }) :
    ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), t 0 = 0 → Monotone t →
      μ (⋂ i : Fin (n + 1), { ω | X (t i) ω = x₀ }) =
        ∏ i : Fin n, μ { ω | X (t i.succ - t i.castSucc) ω = x₀ } := by
  intro n
  induction n with
  | zero =>
    intro t ht0 _
    have heq : (⋂ i : Fin 1, { ω | X (t i) ω = x₀ }) =ᵐ[μ] Set.univ := by
      filter_upwards [hstart] with ω hω
      exact propext ⟨fun _ => trivial, fun _ => Set.mem_iInter.mpr fun i => by
        have hi : i = 0 := Fin.eq_zero i
        rw [hi, ht0]; exact hω⟩
    simp [measure_congr heq]
  | succ n ih =>
    intro t ht0 hmono
    let s : ℝ := t (Fin.last n).castSucc
    have hs : 0 ≤ s := by
      rw [← ht0]
      exact hmono (Fin.zero_le _)
    let I : Set ℝ := Set.range (fun i : Fin (n + 1) => t i.castSucc)
    let J : Set ℝ := { t (Fin.last (n + 1)) - s }
    have hIsub : I ⊆ Set.Icc 0 s := by
      rintro u ⟨i, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← ht0]; exact hmono (Fin.zero_le _)
      · exact hmono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
    have hsI : s ∈ I := ⟨Fin.last n, rfl⟩
    have hIcount : I.Countable := Set.countable_range _
    have hJsub : J ⊆ Set.Ici 0 := by
      rintro v rfl
      exact sub_nonneg.mpr (hmono (Fin.le_last _))
    have hJcount : J.Countable := Set.countable_singleton _
    have hA : { ω | ∀ u ∈ I, X u ω = x₀ } = ⋂ i : Fin (n + 1), { ω | X (t i.castSucc) ω = x₀ } := by
      ext ω; simp [I]
    have hB : { ω | ∀ v ∈ J, X (s + v) ω = x₀ } = { ω | X (t (Fin.last (n + 1))) ω = x₀ } := by
      ext ω; simp [J, add_sub_cancel]
    have hAB : { ω | ∀ u ∈ I, X u ω = x₀ } ∩ { ω | ∀ v ∈ J, X (s + v) ω = x₀ } =
        ⋂ i : Fin (n + 2), { ω | X (t i) ω = x₀ } := by
      rw [hA, hB]
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Fin.forall_fin_succ']
    have hB0 : { ω | ∀ v ∈ J, X v ω = x₀ } = { ω | X (t (Fin.last (n + 1)) - s) ω = x₀ } := by
      ext ω; simp [J]
    rw [← hAB, hmarkov s hs I J hIsub hsI hIcount hJsub hJcount, hA, hB0]
    have ih' := ih (fun i => t i.castSucc) ht0 (fun i j hij => hmono (Fin.castSucc_le_castSucc_iff.mpr hij))
    rw [ih', Fin.prod_univ_castSucc]
    rfl

private lemma not_inst_of_generator_bounded {E Ω : Type*} [MetricSpace E] [CompactSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x₀ : E) (P : ℝ → C(E, ℝ) →L[ℝ] C(E, ℝ)) (X : ℝ → Ω → E)
    (hzero : P 0 = ContinuousLinearMap.id ℝ C(E, ℝ))
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = (P s).comp (P t))
    (hcontr : ∀ t : ℝ, 0 ≤ t → ∀ f : C(E, ℝ), ‖P t f‖ ≤ ‖f‖)
    (hsc : ∀ f : C(E, ℝ), Tendsto (fun t : ℝ => P t f) (𝓝[≥] 0) (𝓝 f))
    (hdense : Dense { f : C(E, ℝ) | ∃ g, IsGeneratorValue P f g })
    (hmeas : ∀ t : ℝ, 0 ≤ t → Measurable (X t))
    (hstart : ∀ᵐ ω ∂μ, X 0 ω = x₀)
    (hrc : ∀ ω : Ω, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t)
    (hsemigroup : ∀ t : ℝ, 0 ≤ t → ∀ f : C(E, ℝ), ∫ ω, f (X t ω) ∂μ = P t f x₀)
    (hmarkov : ∀ s : ℝ, 0 ≤ s → ∀ I J : Set ℝ,
      I ⊆ Set.Icc 0 s → s ∈ I → I.Countable → J ⊆ Set.Ici 0 → J.Countable →
      μ ({ ω | ∀ u ∈ I, X u ω = x₀ } ∩ { ω | ∀ v ∈ J, X (s + v) ω = x₀ }) =
        μ { ω | ∀ u ∈ I, X u ω = x₀ } * μ { ω | ∀ v ∈ J, X v ω = x₀ })
    (hbd_ex : ∃ C : ℝ, ∀ f g : C(E, ℝ), IsGeneratorValue P f g → |g x₀| ≤ C * ‖f‖) :
    μ { ω | exitTime X x₀ ω = 0 } ≠ 1 := by
  obtain ⟨C₀, hC₀⟩ := hbd_ex
  let C := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  have hC : ∀ f g : C(E, ℝ), IsGeneratorValue P f g → |g x₀| ≤ C * ‖f‖ := fun f g hg =>
    (hC₀ f g hg).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f))
  have hsemi := semigroup_bound_of_generator_bound x₀ P hzero hadd hcontr hsc hdense hC_nonneg hC
  let s : ℝ := 1 / (2 * (C + 1))
  have hs_pos : 0 < s := by positivity
  have hCs : C * s ≤ 1 / 2 := by
    dsimp [s]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hfin_ge : ∀ (S : Finset ℝ), (0 : ℝ) ∈ S → (∀ u ∈ S, 0 ≤ u ∧ u ≤ s) →
      ENNReal.ofReal (1 - C * s) ≤ μ { ω | ∀ u ∈ S, X u ω = x₀ } := by
    intro S h0S hS
    let k := S.card
    have hk : 0 < k := Finset.card_pos.mpr ⟨0, h0S⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    let e := S.orderIsoOfFin hn
    let t : Fin (n + 1) → ℝ := fun i => (e i).1
    have ht0 : t 0 = 0 := by
      have h0le : ∀ i : Fin (n + 1), (0 : ℝ) ≤ t i := fun i => (hS (e i).1 (e i).2).1
      have hex : ∃ i, t i = 0 := by
        obtain ⟨i, hi⟩ := e.surjective ⟨0, h0S⟩
        exact ⟨i, congrArg Subtype.val hi⟩
      obtain ⟨i, hi⟩ := hex
      exact le_antisymm (hi ▸ e.monotone (Fin.zero_le i)) (h0le 0)
    have hmono : Monotone t := fun i j hij => e.monotone hij
    have hset : { ω | ∀ u ∈ S, X u ω = x₀ } = ⋂ i : Fin (n + 1), { ω | X (t i) ω = x₀ } := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro h i; exact h (e i).1 (e i).2
      · intro h u hu
        obtain ⟨i, hi⟩ := e.surjective ⟨u, hu⟩
        have : t i = u := congrArg Subtype.val hi
        rw [← this]; exact h i
    rw [hset, finite_stay_prod μ X x₀ hstart hmarkov n t ht0 hmono]
    have hprod_ge : 1 - C * s ≤ ∏ i : Fin n, (μ { ω | X (t i.succ - t i.castSucc) ω = x₀ }).toReal := by
      let a : Fin n → ℝ := fun i => C * (t i.succ - t i.castSucc)
      have ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1 := by
        intro i
        have hdt0 : 0 ≤ t i.succ - t i.castSucc := sub_nonneg.mpr (hmono (Fin.castSucc_le_succ i))
        have hdts : t i.succ - t i.castSucc ≤ s := by
          have h1 : t i.succ ≤ s := (hS _ (e i.succ).2).2
          have h2 : 0 ≤ t i.castSucc := (hS _ (e i.castSucc).2).1
          linarith
        refine ⟨mul_nonneg hC_nonneg hdt0, ?_⟩
        calc C * (t i.succ - t i.castSucc) ≤ C * s := mul_le_mul_of_nonneg_left hdts hC_nonneg
          _ ≤ 1 / 2 := hCs
          _ ≤ 1 := by norm_num
      have hsum : ∑ i : Fin n, a i ≤ C * s := by
        have htele_gen : ∀ (m : ℕ) (u : Fin (m + 1) → ℝ),
            ∑ i : Fin m, (u i.succ - u i.castSucc) = u (Fin.last m) - u 0 := by
          intro m u
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Fin.sum_univ_castSucc]
            have h1 := ihm (fun i => u i.castSucc)
            simp only [Fin.succ_castSucc] at h1 ⊢
            rw [h1, Fin.castSucc_zero, Fin.succ_last]
            ring
        have htele := htele_gen n t
        calc ∑ i : Fin n, a i = C * ∑ i : Fin n, (t i.succ - t i.castSucc) := by
              dsimp [a]; rw [← Finset.mul_sum]
          _ = C * (t (Fin.last n) - t 0) := by rw [htele]
          _ ≤ C * s := by
              apply mul_le_mul_of_nonneg_left _ hC_nonneg
              rw [ht0, sub_zero]
              exact (hS _ (e (Fin.last n)).2).2
      have hbern := bernoulli_prod_sub a ha
      have hfac : ∀ i : Fin n, 1 - a i ≤ (μ { ω | X (t i.succ - t i.castSucc) ω = x₀ }).toReal := by
        intro i
        exact prob_stay_at_time_ge μ x₀ P X hmeas hsemigroup hC_nonneg hsemi (sub_nonneg.mpr (hmono (Fin.castSucc_le_succ i)))
      calc 1 - C * s ≤ 1 - ∑ i : Fin n, a i := by linarith
        _ ≤ ∏ i : Fin n, (1 - a i) := hbern
        _ ≤ ∏ i : Fin n, (μ { ω | X (t i.succ - t i.castSucc) ω = x₀ }).toReal := by
            apply Finset.prod_le_prod
            · intro i _; linarith [(ha i).2]
            · intro i _; exact hfac i
    rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (ENNReal.prod_ne_top fun _ _ => measure_ne_top μ _)]
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_prod]
    exact hprod_ge
  let Qs : Set ℝ := { u : ℝ | 0 ≤ u ∧ u ≤ s ∧ ∃ q : ℚ, (q : ℝ) = u }
  have hQs_count : Qs.Countable :=
    (Set.countable_range (fun q : ℚ => (q : ℝ))).mono fun u ⟨_, _, hq⟩ => hq
  have hQs_ne : Qs.Nonempty := ⟨0, le_rfl, hs_pos.le, 0, Rat.cast_zero⟩
  obtain ⟨seq, hseq⟩ := hQs_count.exists_eq_range hQs_ne
  let S_n : ℕ → Finset ℝ := fun N => insert 0 (insert s ((Finset.range (N + 1)).image seq))
  let A_n : ℕ → Set Ω := fun N => { ω | ∀ u ∈ S_n N, X u ω = x₀ }
  have hA_anti : Antitone A_n := by
    intro m n hmn ω hω u hu
    apply hω
    rcases Finset.mem_insert.mp hu with rfl | hu1
    · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.mp hu1 with rfl | hu2
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu2
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (Nat.add_le_add_right hmn 1)), rfl⟩))
  have hA_meas : ∀ N, MeasurableSet (A_n N) := by
    intro N
    have : A_n N = ⋂ u ∈ S_n N, { ω | X u ω = x₀ } := by ext ω; simp [A_n]
    rw [this]
    refine Finset.measurableSet_biInter _ fun u hu => ?_
    have hu0 : 0 ≤ u := by
      rcases Finset.mem_insert.mp hu with rfl | hu1
      · exact le_rfl
      · rcases Finset.mem_insert.mp hu1 with rfl | hu2
        · exact hs_pos.le
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu2
          have hmem : seq k ∈ Qs := by rw [hseq]; exact ⟨k, rfl⟩
          exact hmem.1
    exact (hmeas u hu0) (measurableSet_singleton x₀)
  have hA_inter : (⋂ N, A_n N) = staySet X x₀ s := by
    rw [staySet_eq_rat X x₀ hrc hs_pos.le]
    ext ω
    simp only [Set.mem_iInter, A_n, Set.mem_setOf_eq]
    constructor
    · intro h
      refine ⟨fun q hq0 hqs => ?_, ?_⟩
      · have hmem : (q : ℝ) ∈ Qs := ⟨hq0, hqs, q, rfl⟩
        rw [hseq] at hmem
        obtain ⟨k, hk⟩ := hmem
        rw [← hk]
        exact h k (seq k) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩)))
      · exact h 0 s (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · rintro ⟨hq, hxs⟩ N u hu
      rcases Finset.mem_insert.mp hu with rfl | hu1
      · simpa using hq 0 (by norm_num) (by simpa using hs_pos.le)
      · rcases Finset.mem_insert.mp hu1 with rfl | hu2
        · exact hxs
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu2
          have hmem : seq k ∈ Qs := by rw [hseq]; exact ⟨k, rfl⟩
          obtain ⟨hq0, hqs, q, hq_eq⟩ := hmem
          rw [← hq_eq] at hq0 hqs ⊢
          exact hq q hq0 hqs
  have htend_A : Tendsto (fun N => μ (A_n N)) atTop (𝓝 (μ (staySet X x₀ s))) := by
    rw [← hA_inter]
    exact tendsto_measure_iInter_atTop (fun N => (hA_meas N).nullMeasurableSet) hA_anti ⟨0, measure_ne_top μ _⟩
  have hstay_ge : ENNReal.ofReal (1 - C * s) ≤ μ (staySet X x₀ s) := by
    apply ge_of_tendsto htend_A
    refine Eventually.of_forall fun N => hfin_ge (S_n N) (Finset.mem_insert_self _ _) fun u hu => ?_
    rcases Finset.mem_insert.mp hu with rfl | hu1
    · exact ⟨le_rfl, hs_pos.le⟩
    · rcases Finset.mem_insert.mp hu1 with rfl | hu2
      · exact ⟨hs_pos.le, le_rfl⟩
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu2
        have hmem : seq k ∈ Qs := by rw [hseq]; exact ⟨k, rfl⟩
        exact ⟨hmem.1, hmem.2.1⟩
  have hstay_pos : 0 < μ (staySet X x₀ s) := by
    have hpos_r : 0 < 1 - C * s := by linarith
    exact (ENNReal.ofReal_pos.mpr hpos_r).trans_le hstay_ge
  have hsub_ne : staySet X x₀ s ⊆ { ω | exitTime X x₀ ω ≠ 0 } := by
    intro ω hω
    have hle : ENNReal.ofReal s ≤ exitTime X x₀ ω := by
      apply le_sInf
      rintro y ⟨t, ⟨ht0, hne⟩, rfl⟩
      apply ENNReal.ofReal_le_ofReal
      by_contra! htlt
      exact hne (hω t ⟨ht0, htlt.le⟩)
    exact ((ENNReal.ofReal_pos.mpr hs_pos).trans_le hle).ne'
  have hne_pos : 0 < μ { ω | exitTime X x₀ ω ≠ 0 } := hstay_pos.trans_le (measure_mono hsub_ne)
  intro h1
  have hmeas0 := measurableSet_exitTime_eq_zero X x₀ hmeas hrc
  have hcomp : { ω | exitTime X x₀ ω = 0 }ᶜ = { ω | exitTime X x₀ ω ≠ 0 } := rfl
  have := prob_compl_eq_one_sub (μ := μ) hmeas0
  rw [hcomp, h1, tsub_self] at this
  exact hne_pos.ne' this

theorem OMA.solution : type_of% @OMA.S_mo_426390.main := by
  intro E Ω _ _ _ _ _ μ _ x₀ P X hzero hadd hcontr hsc hdense hmeas hstart hrc hsemigroup hmarkov
  constructor
  · intro h1 hbd
    exact not_inst_of_generator_bounded μ x₀ P X hzero hadd hcontr hsc hdense hmeas hstart hrc hsemigroup hmarkov hbd h1
  · intro hunbd
    by_contra hnot
    exact hunbd (generator_bounded_of_not_inst μ x₀ P X hmeas hstart hrc hsemigroup hmarkov hnot)
