import OMAStatements.S_mo_235103

/-
Crux (the Brownian reflection principle for a single upper barrier):
For every type Ω with a measurable space, every probability measure P on Ω,
every process B : ℝ≥0 → Ω → ℝ that is Brownian under P, every T : ℝ≥0
with 0 < T, and every x : ℝ with 0 ≤ x,
  P {ω | x < sSup ((fun t => B t ω) '' Set.Icc 0 T)}
    = P {ω | x < B T ω} + P {ω | x < B T ω}.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace OMA

private noncomputable def pathMax {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  sSup ((fun t => B t ω) '' Icc 0 T)

private lemma exists_dense_times {T : ℝ≥0} (hT : 0 < T) :
    ∃ d : ℕ → ℝ≥0, (∀ i, d i ∈ Ioo 0 T) ∧ Icc 0 T ⊆ closure (range d) := by
  let : Nonempty (Ioo (0 : ℝ≥0) T) := (nonempty_Ioo.2 hT).coe_sort
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (Ioo (0 : ℝ≥0) T)
  let d : ℕ → ℝ≥0 := fun n => q n
  refine ⟨d, fun n => (q n).property, ?_⟩
  rw [← closure_Ioo hT.ne]
  apply closure_minimal _ isClosed_closure
  intro t ht
  refine map_mem_closure continuous_subtype_val (hq ⟨t, ht⟩) ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i, rfl⟩

private lemma sample_open {T : ℝ≥0} {d : ℕ → ℝ≥0} (hd : Icc 0 T ⊆ closure (range d))
    {U : Set ℝ≥0} (hU : IsOpen U) {t : ℝ≥0} (ht : t ∈ Icc 0 T) (htU : t ∈ U) :
    ∃ i, d i ∈ U := by
  obtain ⟨_, hu, ⟨i, rfl⟩⟩ := (mem_closure_iff.1 (hd ht)) U hU htU
  exact ⟨i, hu⟩

private lemma exists_sample_lt {T : ℝ≥0} {d : ℕ → ℝ≥0}
    (hd : Icc 0 T ⊆ closure (range d)) {f : ℝ≥0 → ℝ} (hf : Continuous f)
    {x : ℝ} {t : ℝ≥0} (ht : t ∈ Icc 0 T) (hx : x < f t) :
    ∃ i, x < f (d i) :=
  sample_open hd (isOpen_lt continuous_const hf) ht hx

private lemma sup_eq_sample_sup {T : ℝ≥0} {d : ℕ → ℝ≥0}
    (hd : Icc 0 T ⊆ closure (range d)) (hd' : ∀ i, d i ∈ Icc 0 T)
    {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    sSup (f '' Icc 0 T) = ⨆ i, f (d i) := by
  have hb : BddAbove (f '' Icc 0 T) := (isCompact_Icc.image hf).bddAbove
  have hbd : BddAbove (range (fun i => f (d i))) :=
    hb.mono (range_subset_iff.2 fun i => mem_image_of_mem f (hd' i))
  apply le_antisymm
  · apply csSup_le (nonempty_Icc.2 (zero_le (a := T)) |>.image f)
    rintro _ ⟨t, ht, rfl⟩
    by_contra! h
    obtain ⟨i, hi⟩ := exists_sample_lt hd hf ht h
    exact hi.not_ge (le_ciSup hbd i)
  · exact ciSup_le (fun i => le_csSup hb (mem_image_of_mem f (hd' i)))

private lemma max_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {T : ℝ≥0} (hT : 0 < T) :
    AEMeasurable (pathMax B T) P := by
  obtain ⟨d, hd, hcl⟩ := exists_dense_times hT
  refine (AEMeasurable.iSup (fun i => hB.aemeasurable (d i))).congr ?_
  exact hB.cont.mono fun ω hω =>
    (sup_eq_sample_sup hcl (fun i => Ioo_subset_Icc_self (hd i)) hω).symm

private lemma exists_sample_before_barrier {T : ℝ≥0} {d : ℕ → ℝ≥0}
    (hd : Icc 0 T ⊆ closure (range d)) {f : ℝ≥0 → ℝ} (hf : Continuous f)
    {x y : ℝ} (h0 : f 0 ≤ x) (hxy : x < y) (hy : y ≤ f T) :
    ∃ i, x < f (d i) ∧ ∀ t ≤ d i, f t < y := by
  let S := Icc (0 : ℝ≥0) T ∩ f ⁻¹' Ici y
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_Ici.preimage hf)
  obtain ⟨s, hs, hsmin⟩ := hS.exists_isLeast ⟨T, ⟨zero_le, le_rfl⟩, hy⟩
  have hsy : y ≤ f s := hs.2
  have hsT : s ≤ T := hs.1.2
  obtain ⟨v, hv, hvf⟩ :=
    intermediate_value_Icc (zero_le (a := s)) hf.continuousOn
      (show (x + y) / 2 ∈ Icc (f 0) (f s) from ⟨by linarith, by linarith⟩)
  have hvs : v < s := lt_of_le_of_ne hv.2 (by
    intro he
    rw [he] at hvf
    linarith)
  have hopen : IsOpen ({t | x < f t} ∩ Iio s) :=
    (isOpen_lt continuous_const hf).inter isOpen_Iio
  obtain ⟨i, hi₁, hi₂⟩ :=
    sample_open hd hopen (show v ∈ Icc 0 T from ⟨zero_le, hv.2.trans hsT⟩)
      (show v ∈ {t | x < f t} ∩ Iio s from ⟨by change x < f v; linarith, hvs⟩)
  refine ⟨i, hi₁, fun t ht => lt_of_not_ge ?_⟩
  intro hy'
  have ht' : t < s := ht.trans_lt hi₂
  exact ht'.not_ge (hsmin (show t ∈ S from ⟨⟨zero_le, ht'.le.trans hsT⟩, hy'⟩))

private lemma gaussian_atom {x m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m v {x} = 0 :=
  gaussianReal_absolutelyContinuous m hv (by simp)

private lemma gaussian_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal 0 v) P) (hv : v ≠ 0) :
    P (Z ⁻¹' Ioi 0) = 1 / 2 := by
  have hneg : HasLaw (fun ω => -Z ω) (gaussianReal 0 v) P := by
    simpa only [neg_zero, Pi.neg_def] using gaussianReal_neg hZ
  have heq : P (Z ⁻¹' Iio 0) = P (Z ⁻¹' Ioi 0) := by
    calc
      P (Z ⁻¹' Iio 0) = P ((fun ω => -Z ω) ⁻¹' Ioi 0) := by
        congr 1
        ext ω
        simp
      _ = _ := (hneg.measure_eq measurableSet_Ioi).trans (hZ.measure_eq measurableSet_Ioi).symm
  have hzero : P (Z ⁻¹' {0}) = 0 := (hZ.measure_eq (measurableSet_singleton _)).trans (gaussian_atom hv)
  have hu : (Z ⁻¹' Ioi 0) ∪ (Z ⁻¹' Iio 0) = (Z ⁻¹' {0})ᶜ := by
    ext ω
    change (0 < Z ω ∨ Z ω < 0) ↔ Z ω ≠ 0
    exact lt_or_lt_iff_ne.trans (ne_comm)
  have hdis : Disjoint (Z ⁻¹' Ioi 0) (Z ⁻¹' Iio 0) :=
    Set.disjoint_left.2 fun ω hp hn => (lt_asymm (show 0 < Z ω from hp) (show Z ω < 0 from hn))
  have htotal : P (Z ⁻¹' Ioi 0) + P (Z ⁻¹' Ioi 0) = 1 := by
    nth_rw 2 [← heq]
    rw [← measure_union₀ (hZ.aemeasurable.nullMeasurable measurableSet_Iio) hdis.aedisjoint,
      hu, measure_compl₀ (hZ.aemeasurable.nullMeasurable (measurableSet_singleton _)) (by finiteness),
      hzero, tsub_zero, measure_univ]
  calc
    P (Z ⁻¹' Ioi 0) = (P (Z ⁻¹' Ioi 0) + P (Z ⁻¹' Ioi 0)) / 2 := by
      rw [ENNReal.add_div, ENNReal.add_halves]
    _ = 1 / 2 := by rw [htotal]

private lemma tendsto_measure_of_eventually_mem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A : Set Ω} {U : ℕ → Set Ω}
    (hA : NullMeasurableSet A P) (hU : ∀ n, NullMeasurableSet (U n) P)
    (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ U n ↔ ω ∈ A) :
    Tendsto (fun n => P (U n)) atTop (𝓝 (P A)) := by
  have hlim :=
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      (measurableSet_toMeasurable P A) (fun n => measurableSet_toMeasurable P (U n)) (by
        filter_upwards [hA.toMeasurable_ae_eq.mem_iff,
          ae_all_iff.2 (fun n => (hU n).toMeasurable_ae_eq.mem_iff), h] with ω hω hω' hω''
        filter_upwards [hω''] with n hn
        exact (hω' n).trans (hn.trans hω.symm))
  have hu : (fun n => P (toMeasurable P (U n))) = fun n => P (U n) :=
    funext fun n => measure_toMeasurable (U n)
  rw [hu, measure_toMeasurable] at hlim
  exact hlim

private def firstCross {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (S : Finset ℝ≥0) (x : ℝ) (t : ℝ≥0) : Set Ω :=
  {ω | x < B t ω ∧ ∀ s ∈ S, s < t → B s ω ≤ x}

private lemma first_cross_exists {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {S : Finset ℝ≥0}
    {x : ℝ} {ω : Ω} (h : ∃ t ∈ S, x < B t ω) :
    ∃ t ∈ S, ω ∈ firstCross B S x t := by
  classical
  let C := S.filter fun t => x < B t ω
  have hc : C.Nonempty := by
    obtain ⟨t, ht, htx⟩ := h
    exact ⟨t, Finset.mem_filter.2 ⟨ht, htx⟩⟩
  let t := C.min' hc
  have ht := Finset.mem_filter.1 (C.min'_mem hc)
  refine ⟨t, ht.1, ht.2, fun s hs hst => ?_⟩
  by_contra! hh
  exact hst.not_ge (C.min'_le s (Finset.mem_filter.2 ⟨hs, hh⟩))

private lemma first_cross_past {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (S : Finset ℝ≥0) (x : ℝ) (t : ℝ≥0) :
    ∃ E : Set (Iic t → ℝ), MeasurableSet E ∧
      (fun ω (s : Iic t) => B s ω) ⁻¹' E = firstCross B S x t := by
  classical
  let D := S.filter fun s => s < t
  let p : D → Iic t := fun s => ⟨s, (Finset.mem_filter.1 s.property).2.le⟩
  let E : Set (Iic t → ℝ) :=
    (fun w => w ⟨t, mem_Iic.2 le_rfl⟩) ⁻¹' Ioi x ∩
      ⋂ s : D, (fun w => w (p s)) ⁻¹' Iic x
  refine ⟨E, (measurable_pi_apply _ measurableSet_Ioi).inter
    (MeasurableSet.iInter (fun s => measurable_pi_apply (p s) measurableSet_Iic)), ?_⟩
  ext ω
  simp only [E, mem_preimage, mem_inter_iff, mem_Ioi, mem_iInter, mem_Iic]
  change (x < B t ω ∧ ∀ s : D, B s ω ≤ x) ↔
    (x < B t ω ∧ ∀ s ∈ S, s < t → B s ω ≤ x)
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨h, fun s hs hst => hp ⟨s, Finset.mem_filter.2 ⟨hs, hst⟩⟩⟩
  · rintro ⟨h, hp⟩
    exact ⟨h, fun s => hp s (Finset.mem_filter.1 s.property).1
      (Finset.mem_filter.1 s.property).2⟩

private lemma first_cross_null {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (S : Finset ℝ≥0) (x : ℝ) (t : ℝ≥0) :
    NullMeasurableSet (firstCross B S x t) P := by
  classical
  have he : firstCross B S x t =
      {ω | x < B t ω} ∩ ⋂ s ∈ S.filter (· < t), {ω | B s ω ≤ x} := by
    ext ω
    simp [firstCross, Finset.mem_filter, and_imp]
  rw [he]
  exact (nullMeasurableSet_lt aemeasurable_const (hB.aemeasurable t)).inter
    ((S.filter (· < t)).nullMeasurableSet_biInter fun s _ =>
      nullMeasurableSet_le (hB.aemeasurable s) aemeasurable_const)

private lemma first_cross_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (S : Finset ℝ≥0) (x : ℝ) {t T : ℝ≥0} (ht : t < T) :
    P (firstCross B S x t ∩ {ω | B t ω < B T ω}) = P (firstCross B S x t) / 2 := by
  obtain ⟨E, hm, he⟩ := first_cross_past (B := B) S x t
  let Z : Ω → ℝ := fun ω => B T ω - B t ω
  have hZ : HasLaw Z (gaussianReal 0 (T - t)) P := by
    simpa only [Z, add_tsub_cancel_of_le ht.le] using (hB.shift t).hasLaw_eval (T - t)
  have hi : IndepFun Z (fun ω (s : Iic t) => B s ω) P := by
    simpa only [Z, Function.comp_def, id_eq, add_tsub_cancel_of_le ht.le] using
      (hB.indepFun_shift t).comp (measurable_pi_apply (T - t)) measurable_id
  have hz : Z ⁻¹' Ioi 0 = {ω | B t ω < B T ω} := by
    ext ω
    change 0 < B T ω - B t ω ↔ B t ω < B T ω
    exact sub_pos
  rw [← hz, ← he, inter_comm, hi.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi hm,
    gaussian_half hZ (tsub_pos_of_lt ht).ne']
  simp only [div_eq_mul_inv, one_mul, mul_comm]

private lemma first_cross_disjoint {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (S : Finset ℝ≥0) (x : ℝ) : (↑S : Set ℝ≥0).PairwiseDisjoint (firstCross B S x) := by
  intro t ht s hs hts
  apply Set.disjoint_left.2
  intro ω hωt hωs
  rcases lt_or_gt_of_ne hts with h | h
  · exact hωt.1.not_ge (hωs.2 t ht h)
  · exact hωs.1.not_ge (hωt.2 s hs h)

private lemma reflection_upper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (T : ℝ≥0) (hT : 0 < T) (x : ℝ) (hx : 0 ≤ x) :
    P {ω | x < pathMax B T ω} = P {ω | x < B T ω} + P {ω | x < B T ω} := by
  classical
  obtain ⟨d, hd, hcl⟩ := exists_dense_times hT
  let S : ℕ → Finset ℝ≥0 := fun n => (Finset.range n).image d
  let A : ℕ → Set Ω := fun n => ⋃ t ∈ S n, firstCross B (S n) x t
  let R : ℕ → Set Ω := fun n => ⋃ t ∈ S n, firstCross B (S n) x t ∩ {ω | B t ω < B T ω}
  have hA n : NullMeasurableSet (A n) P :=
    (S n).nullMeasurableSet_biUnion fun t _ => first_cross_null hB (S n) x t
  have hR n : NullMeasurableSet (R n) P :=
    (S n).nullMeasurableSet_biUnion fun t _ =>
      (first_cross_null hB (S n) x t).inter (nullMeasurableSet_lt (hB.aemeasurable t) (hB.aemeasurable T))
  have ht_lt {n t} (ht : t ∈ S n) : t < T := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ht
    exact (hd i).2
  have ht_mem {n t} (ht : t ∈ S n) : t ∈ Icc 0 T := ⟨zero_le, (ht_lt ht).le⟩
  have hd_mem {i n} (hi : i < n) : d i ∈ S n := Finset.mem_image_of_mem d (Finset.mem_range.2 hi)
  have hhalf n : P (R n) = P (A n) / 2 := by
    have hda := first_cross_disjoint B (S n) x
    have hdr := hda.mono (g := fun t => firstCross B (S n) x t ∩ {ω | B t ω < B T ω})
      fun _ => inter_subset_left
    simp only [R, A]
    rw [measure_biUnion_finset₀ hdr.aedisjoint, measure_biUnion_finset₀ hda.aedisjoint]
    · simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t ht
      exact first_cross_half hB (S n) x (ht_lt ht)
    · exact fun t _ => first_cross_null hB (S n) x t
    · exact fun t _ => (first_cross_null hB (S n) x t).inter
        (nullMeasurableSet_lt (hB.aemeasurable t) (hB.aemeasurable T))
  have hAlim : Tendsto (fun n => P (A n)) atTop (𝓝 (P {ω | x < pathMax B T ω})) := by
    apply tendsto_measure_of_eventually_mem (nullMeasurableSet_lt aemeasurable_const (max_aemeasurable hB hT)) hA
    filter_upwards [hB.cont] with ω hω
    have hb : BddAbove ((fun t => B t ω) '' Icc 0 T) := (isCompact_Icc.image hω).bddAbove
    have hfwd (n) (hn : ω ∈ A n) : x < pathMax B T ω := by
      obtain ⟨t, ht, htx⟩ := mem_iUnion₂.1 hn
      exact htx.1.trans_le (le_csSup hb (mem_image_of_mem _ (ht_mem ht)))
    by_cases hw : x < pathMax B T ω
    · obtain ⟨_, ⟨t, ht, rfl⟩, htx⟩ :=
        (lt_csSup_iff hb ((nonempty_Icc.2 (zero_le (a := T))).image _)).1 hw
      obtain ⟨i, hi⟩ := exists_sample_lt hcl hω ht htx
      filter_upwards [eventually_gt_atTop i] with n hn
      refine ⟨hfwd n, fun _ => ?_⟩
      obtain ⟨s, hs, hfirst⟩ := first_cross_exists (B := B) (ω := ω) ⟨d i, hd_mem hn, hi⟩
      exact mem_iUnion₂.2 ⟨s, hs, hfirst⟩
    · exact Eventually.of_forall fun n => ⟨hfwd n, fun h => (hw h).elim⟩
  have hRlim : Tendsto (fun n => P (R n)) atTop (𝓝 (P {ω | x < B T ω})) := by
    apply tendsto_measure_of_eventually_mem (nullMeasurableSet_lt aemeasurable_const (hB.aemeasurable T)) hR
    filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero] with ω hω hω0
    have hfwd (n) (hn : ω ∈ R n) : x < B T ω := by
      obtain ⟨t, _, ht⟩ := mem_iUnion₂.1 hn
      exact ht.1.1.trans ht.2
    by_cases he : x < B T ω
    · obtain ⟨i, hi, himax⟩ := exists_sample_before_barrier hcl hω (hω0 ▸ hx) he le_rfl
      filter_upwards [eventually_gt_atTop i] with n hn
      refine ⟨hfwd n, fun _ => ?_⟩
      obtain ⟨t, ht, hfirst⟩ := first_cross_exists (B := B) (ω := ω) ⟨d i, hd_mem hn, hi⟩
      have hti : t ≤ d i := by
        by_contra! hh
        exact hi.not_ge (hfirst.2 (d i) (hd_mem hn) hh)
      exact mem_iUnion₂.2 ⟨t, ht, hfirst, himax t hti⟩
    · exact Eventually.of_forall fun n => ⟨hfwd n, fun h => (he h).elim⟩
  have hlim := ENNReal.Tendsto.div_const (b := 2) hAlim (Or.inr (by norm_num))
  have heq := tendsto_nhds_unique (hlim.congr fun n => (hhalf n).symm) hRlim
  rw [← heq, ENNReal.add_halves]

private lemma pathMax_nonneg {T : ℝ≥0} {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (h0 : f 0 = 0) : 0 ≤ sSup (f '' Icc 0 T) := by
  rw [← h0]
  exact le_csSup (isCompact_Icc.image hf).bddAbove
    (mem_image_of_mem f ⟨le_rfl, zero_le⟩)

private lemma law_abs_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) P) :
    HasLaw (fun ω => |Z ω|) ((gaussianReal 0 v).map abs) P :=
  HasLaw.fun_comp ⟨measurable_abs.aemeasurable, rfl⟩ hZ

private lemma law_pathMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) :
    HasLaw (pathMax B T) ((gaussianReal 0 T).map abs) P := by
  let g : Ω → ℝ := fun ω => |B T ω|
  have hg : HasLaw g ((gaussianReal 0 T).map abs) P := law_abs_gaussian (hB.hasLaw_eval T)
  have hm := max_aemeasurable hB hT
  refine ⟨hm, ?_⟩
  rw [← hg.map_eq]
  apply Measure.ext_of_Iic
  intro x
  have htail : P {ω | x < pathMax B T ω} = P {ω | x < g ω} := by
    by_cases hx : 0 ≤ x
    · rw [reflection_upper P B hB T hT x hx]
      have habs : {ω | x < g ω} = {ω | x < B T ω} ∪ {ω | x < -B T ω} := by
        ext ω
        change x < |B T ω| ↔ x < B T ω ∨ x < -B T ω
        exact lt_abs
      have hdis : Disjoint {ω | x < B T ω} {ω | x < -B T ω} := by
        apply Set.disjoint_left.2
        intro ω h₁ h₂
        change x < B T ω at h₁
        change x < -B T ω at h₂
        linarith
      have hneg : HasLaw (fun ω => -B T ω) (gaussianReal 0 T) P := by
        simpa only [Pi.neg_def, neg_zero] using gaussianReal_neg (hB.hasLaw_eval T)
      have heq : P {ω | x < -B T ω} = P {ω | x < B T ω} :=
        (hneg.measure_eq measurableSet_Ioi).trans
          ((hB.hasLaw_eval T).measure_eq measurableSet_Ioi).symm
      rw [habs, measure_union₀ (nullMeasurableSet_lt aemeasurable_const hneg.aemeasurable)
        hdis.aedisjoint, heq]
    · apply measure_congr
      filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero] with ω hω hω0
      apply propext
      exact iff_of_true ((lt_of_not_ge hx).trans_le (pathMax_nonneg hω hω0))
        ((lt_of_not_ge hx).trans_le (abs_nonneg _))
  rw [Measure.map_apply_of_aemeasurable hm measurableSet_Iic,
    Measure.map_apply_of_aemeasurable hg.aemeasurable measurableSet_Iic, ← compl_Ioi, preimage_compl,
    preimage_compl, measure_compl₀ (hm.nullMeasurable measurableSet_Ioi) (by finiteness),
    measure_compl₀ (hg.aemeasurable.nullMeasurable measurableSet_Ioi) (by finiteness)]
  exact congrArg (fun z => P univ - z) htail

private noncomputable def shiftMax {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (a T : ℝ≥0) : Ω → ℝ :=
  pathMax (fun v ω => W (a + v) ω - W a ω) T

private lemma indep_shiftMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (a : ℝ≥0) {T : ℝ≥0} (hT : 0 < T) :
    IndepFun (shiftMax W a T) (W a) P := by
  obtain ⟨d, hd, hcl⟩ := exists_dense_times hT
  let F : (ℝ≥0 → ℝ) → ℝ := fun w => ⨆ i, w (d i)
  have hm : Measurable F := Measurable.iSup (fun i => measurable_pi_apply (d i))
  have hi := (hW.indepFun_shift a).comp hm (measurable_pi_apply (⟨a, mem_Iic.2 le_rfl⟩ : Iic a))
  refine hi.congr ?_ (ae_eq_refl (W a))
  filter_upwards [(hW.shift a).cont] with ω hω
  exact (sup_eq_sample_sup hcl (fun i => Ioo_subset_Icc_self (hd i)) hω).symm

private lemma path_all_ne_zero {a b : ℝ≥0} (hab : a ≤ b) {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    (∀ t ∈ Icc a b, f t ≠ 0) ↔
      (∀ t ∈ Icc a b, f t < 0) ∨ (∀ t ∈ Icc a b, 0 < f t) := by
  constructor
  · intro h
    rcases lt_or_gt_of_ne (h a ⟨le_rfl, hab⟩) with ha | ha
    · left
      intro t ht
      by_contra! ht'
      obtain ⟨u, hu, hu0⟩ :=
        intermediate_value_Icc ht.1 hf.continuousOn (show 0 ∈ Icc (f a) (f t) from ⟨ha.le, ht'⟩)
      exact h u ⟨hu.1, hu.2.trans ht.2⟩ hu0
    · right
      intro t ht
      by_contra! ht'
      obtain ⟨u, hu, hu0⟩ :=
        intermediate_value_Icc' ht.1 hf.continuousOn (show 0 ∈ Icc (f t) (f a) from ⟨ht', ha.le⟩)
      exact h u ⟨hu.1, hu.2.trans ht.2⟩ hu0
  · rintro (h | h) t ht
    · exact (h t ht).ne
    · exact (h t ht).ne'

private lemma shiftMax_lt_neg_iff {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (W · ω)) {a b : ℝ≥0} (hab : a ≤ b) :
    shiftMax W a (b - a) ω < -W a ω ↔ ∀ t ∈ Icc a b, W t ω < 0 := by
  let f : ℝ≥0 → ℝ := fun v => W (a + v) ω - W a ω
  have hf : Continuous f := by
    exact (hc.comp (continuous_const.add continuous_id)).sub continuous_const
  obtain ⟨v, hv, hmax⟩ := (isCompact_Icc (a := 0) (b := b - a)).exists_isMaxOn
    (nonempty_Icc.2 zero_le) hf.continuousOn
  have hs : shiftMax W a (b - a) ω = f v := by
    apply IsGreatest.csSup_eq
    refine ⟨mem_image_of_mem f hv, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hmax hu
  rw [hs]
  constructor
  · intro h t ht
    let u := t - a
    have hu : u ∈ Icc 0 (b - a) := ⟨zero_le, tsub_le_tsub_right ht.2 _⟩
    have hfu : f u ≤ f v := hmax hu
    have hft : f u = W t ω - W a ω := by
      simp only [f, u, add_tsub_cancel_of_le ht.1]
    linarith
  · intro h
    have hvt : a + v ∈ Icc a b := ⟨le_add_right le_rfl,
      (add_le_add_right hv.2 a).trans_eq (add_tsub_cancel_of_le hab)⟩
    have := h (a + v) hvt
    change W (a + v) ω - W a ω < -W a ω
    linarith

private lemma scaled_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (v : ℝ≥0) :
    HasLaw (fun ω => Real.sqrt (v : ℝ) * Z ω) (gaussianReal 0 v) P := by
  have hv : NNReal.mk ((Real.sqrt (v : ℝ)) ^ 2) (sq_nonneg _) = v :=
    Subtype.ext (Real.sq_sqrt v.property)
  simpa only [mul_zero, mul_one, hv] using gaussianReal_const_mul hZ (Real.sqrt (v : ℝ))

private lemma gaussian_abs_tie {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} {a d : ℝ≥0}
    (hU : HasLaw U (gaussianReal 0 a) P) (hV : HasLaw V (gaussianReal 0 d) P)
    (hUV : IndepFun U V P) (hd : d ≠ 0) :
    P {ω | |V ω| = |U ω|} = 0 := by
  let E : Set (ℝ × ℝ) := {p | |p.2| = |p.1|}
  have hm : MeasurableSet E :=
    measurableSet_eq_fun (measurable_abs.comp measurable_snd) (measurable_abs.comp measurable_fst)
  calc
    P {ω | |V ω| = |U ω|} = (gaussianReal 0 a).prod (gaussianReal 0 d) E :=
      (hUV.hasLaw_prod hU hV).measure_eq hm
    _ = 0 := by
      rw [Measure.prod_apply hm]
      have hz (u : ℝ) : gaussianReal 0 d (Prod.mk u ⁻¹' E) = 0 := by
        have he : Prod.mk u ⁻¹' E = {u} ∪ {-u} := by
          ext z
          change |z| = |u| ↔ z ∈ {u} ∪ {-u}
          simpa only [mem_union, mem_singleton_iff] using (abs_eq_abs (a := z) (b := u))
        rw [he]
        exact measure_union_null (gaussian_atom hd) (gaussian_atom hd)
      simp only [hz, lintegral_zero]

private lemma shiftMax_nonneg_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (a T : ℝ≥0) :
    ∀ᵐ ω ∂P, 0 ≤ shiftMax W a T ω := by
  filter_upwards [(hW.shift a).cont] with ω hω
  exact pathMax_nonneg hω (by simp)

private lemma opposite_events_disjoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L R Z : Ω → ℝ} (hL : ∀ᵐ ω ∂P, 0 ≤ L ω) (hR : ∀ᵐ ω ∂P, 0 ≤ R ω) :
    AEDisjoint P {ω | L ω < -Z ω} {ω | R ω < Z ω} := by
  apply ae_eq_empty.1
  filter_upwards [hL, hR] with ω h₁ h₂
  apply propext
  change (L ω < -Z ω ∧ R ω < Z ω) ↔ False
  exact iff_false_intro (fun ⟨hl, hr⟩ => by linarith)

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_235103.main := by
  intro Ω _ P _ W hW a b hab X Y hX hY hXY
  let d := b - a
  have hd : 0 < d := tsub_pos_of_lt hab
  let S := shiftMax W a d
  let N := shiftMax (-W) a d
  have hS : HasLaw S ((gaussianReal 0 d).map abs) P := law_pathMax (hW.shift a) hd
  have hN : HasLaw N ((gaussianReal 0 d).map abs) P := law_pathMax (hW.neg.shift a) hd
  have hWa := hW.hasLaw_eval a
  have hSind : IndepFun S (W a) P := indep_shiftMax hW a hd
  have hNind : IndepFun N (W a) P := by
    refine ((indep_shiftMax hW.neg a hd).comp measurable_id measurable_neg).congr
      (ae_eq_refl N) ?_
    exact Eventually.of_forall fun ω => neg_neg (W a ω)
  have hSL := hSind.hasLaw_prod hS hWa
  have hNL := hNind.hasLaw_prod hN hWa
  change P {ω | ∀ s ∈ Icc a b, W s ω ≠ 0} = P {ω | S ω < |W a ω|} ∧
    P {ω | S ω < |W a ω|} =
      P {ω | Real.sqrt (d : ℝ) * |Y ω| ≤ Real.sqrt (a : ℝ) * |X ω|}
  constructor
  · let L := {ω | S ω < -W a ω}
    let R := {ω | S ω < W a ω}
    let R' := {ω | N ω < W a ω}
    have hSnon : ∀ᵐ ω ∂P, 0 ≤ S ω := shiftMax_nonneg_ae hW a d
    have hNnon : ∀ᵐ ω ∂P, 0 ≤ N ω := shiftMax_nonneg_ae hW.neg a d
    have hR : NullMeasurableSet R P := nullMeasurableSet_lt hS.aemeasurable hWa.aemeasurable
    have hR' : NullMeasurableSet R' P := nullMeasurableSet_lt hN.aemeasurable hWa.aemeasurable
    have hsame : P R' = P R := by
      have hm : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
        measurableSet_lt measurable_fst measurable_snd
      exact (hNL.measure_eq hm).trans (hSL.measure_eq hm).symm
    calc
      P {ω | ∀ s ∈ Icc a b, W s ω ≠ 0} = P (L ∪ R') := by
        apply measure_congr
        filter_upwards [hW.cont] with ω hc
        apply propext
        change (∀ s ∈ Icc a b, W s ω ≠ 0) ↔ S ω < -W a ω ∨ N ω < W a ω
        have hn : N ω < W a ω ↔ ∀ t ∈ Icc a b, 0 < W t ω := by
          have hc' : Continuous ((-W) · ω) := hc.neg
          simpa only [N, d, Pi.neg_def, neg_neg, neg_lt_zero] using shiftMax_lt_neg_iff hc' hab.le
        rw [shiftMax_lt_neg_iff hc hab.le, hn]
        exact path_all_ne_zero hab.le hc
      _ = P L + P R' := measure_union₀ hR' (opposite_events_disjoint hSnon hNnon)
      _ = P L + P R := by rw [hsame]
      _ = P (L ∪ R) := (measure_union₀ hR (opposite_events_disjoint hSnon hSnon)).symm
      _ = P {ω | S ω < |W a ω|} := by
        congr 1
        ext ω
        change (S ω < -W a ω ∨ S ω < W a ω) ↔ S ω < |W a ω|
        exact or_comm.trans lt_abs.symm
  · let U : Ω → ℝ := fun ω => Real.sqrt (a : ℝ) * X ω
    let V : Ω → ℝ := fun ω => Real.sqrt (d : ℝ) * Y ω
    have hU : HasLaw U (gaussianReal 0 a) P := scaled_gaussian hX a
    have hV : HasLaw V (gaussianReal 0 d) P := scaled_gaussian hY d
    have hUV : IndepFun U V P :=
      hXY.comp (measurable_id.const_mul _) (measurable_id.const_mul _)
    have hVU : IndepFun (fun ω => |V ω|) U P :=
      hUV.symm.comp measurable_abs measurable_id
    have hVL := hVU.hasLaw_prod (law_abs_gaussian hV) hU
    have hm : MeasurableSet {p : ℝ × ℝ | p.1 < |p.2|} :=
      measurableSet_lt measurable_fst (measurable_abs.comp measurable_snd)
    have hne : ∀ᵐ ω ∂P, |V ω| ≠ |U ω| := by
      rw [ae_iff]
      simpa only [not_not] using gaussian_abs_tie hU hV hUV hd.ne'
    calc
      P {ω | S ω < |W a ω|} = P {ω | |V ω| < |U ω|} :=
        (hSL.measure_eq hm).trans (hVL.measure_eq hm).symm
      _ = P {ω | |V ω| ≤ |U ω|} := by
        apply measure_congr
        filter_upwards [hne] with ω hω
        apply propext
        change (|V ω| < |U ω|) ↔ |V ω| ≤ |U ω|
        exact lt_iff_le_and_ne.trans (and_iff_left hω)
      _ = P {ω | Real.sqrt (d : ℝ) * |Y ω| ≤ Real.sqrt (a : ℝ) * |X ω|} := by
        simp only [U, V, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
