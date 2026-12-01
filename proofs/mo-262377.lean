import OMAStatements.S_mo_262377

/-!
# Proof of MathOverflow 262377: Discontinuous growth function of a l.c.s.c. group
-/

theorem OMA.solution : type_of% @OMA.S_mo_262377.main := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  refine ⟨AddCircle (1 : ℝ) × ℤ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro hdisc
    have hopen : IsOpen ({(0 : AddCircle (1 : ℝ) × ℤ)} : Set (AddCircle (1 : ℝ) × ℤ)) :=
      isOpen_discrete _
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen 0 rfl
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hr_pos (by norm_num : (0 : ℝ) < 1 / 2))
    let x : ℝ := 1 / ((n : ℝ) + 1)
    have hx_pos : 0 < x := by positivity
    have hx_lt_half : |x| ≤ |1| / 2 := by
      rw [abs_of_pos hx_pos, abs_one]
      simpa [x, one_div] using (lt_of_lt_of_le hn (min_le_right _ _)).le
    have hx_norm : ‖(x : AddCircle (1 : ℝ))‖ = x := by
      rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hx_lt_half, abs_of_pos hx_pos]
    have hx_ne : (x : AddCircle (1 : ℝ)) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx_norm
      linarith
    have hmem : ((x : AddCircle (1 : ℝ)), (0 : ℤ)) ∈
        Metric.ball (0 : AddCircle (1 : ℝ) × ℤ) r := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · have hlt_r : x < r := by
          simpa [x, one_div] using lt_of_lt_of_le hn (min_le_left _ _)
        rw [dist_eq_norm]
        simpa [hx_norm] using hlt_r
      · simpa using hr_pos
    have hzero := hr_sub hmem
    simp only [Set.mem_singleton_iff, Prod.mk_eq_zero] at hzero
    exact hx_ne hzero.1
  · intro g x y
    rw [Prod.dist_eq, Prod.dist_eq]
    congr 1
    · simp [dist_eq_norm]
    · simp [Int.dist_eq]
  · intro μ hμ hcont
    let U : ℤ → Set (AddCircle (1 : ℝ) × ℤ) := fun k => Set.univ ×ˢ {k}
    have hcircle : ∀ a : AddCircle (1 : ℝ), dist a 0 ≤ 1 / 2 := fun a => by
      simpa [dist_eq_norm] using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := a)
    have hball1 : Metric.ball (0 : AddCircle (1 : ℝ) × ℤ) 1 = U 0 := by
      ext p
      simp only [Metric.mem_ball, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, max_lt_iff,
        U, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
      constructor
      · rintro ⟨_, h2⟩
        rw [Int.dist_eq, Int.cast_zero, sub_zero, ← Int.cast_abs] at h2
        have hlt1 : |p.2| < 1 := Int.cast_lt (R := ℝ).mp (by simpa only [Int.cast_one] using h2)
        exact Int.abs_lt_one_iff.mp hlt1
      · intro hp
        refine ⟨(hcircle p.1).trans_lt (by norm_num), ?_⟩
        simp [hp]
    have hball_mid : ∀ r : ℝ, 1 < r → r < 2 →
        Metric.ball (0 : AddCircle (1 : ℝ) × ℤ) r = U (-1) ∪ U 0 ∪ U 1 := by
      intro r hr1 hr2
      ext p
      simp only [Metric.mem_ball, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, max_lt_iff,
        Set.mem_union, U, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
      constructor
      · rintro ⟨_, h2⟩
        rw [Int.dist_eq, Int.cast_zero, sub_zero, ← Int.cast_abs] at h2
        have hlt2 : |p.2| < 2 := Int.cast_lt.mp (h2.trans hr2)
        rcases abs_lt.mp hlt2 with ⟨hlt2a, hlt2b⟩
        omega
      · intro hp
        refine ⟨(hcircle p.1).trans_lt (lt_trans (by norm_num) hr1), ?_⟩
        rcases hp with (hp | hp) | hp <;> simp [hp] <;> linarith
    have hU0_open : IsOpen (U 0) := isOpen_univ.prod (isOpen_discrete _)
    have hU0_ne : (U 0).Nonempty := ⟨(0, 0), Set.mem_univ _, rfl⟩
    have hU0_pos : 0 < μ (U 0) := hU0_open.measure_pos μ hU0_ne
    have hU0_lt_top : μ (U 0) < ⊤ := (isCompact_univ.prod isCompact_singleton).measure_lt_top
    have hU_trans : ∀ k : ℤ, μ (U k) = μ (U 0) := by
      intro k
      have heq : U k = (fun p : AddCircle (1 : ℝ) × ℤ => (0, -k) + p) ⁻¹' U 0 := by
        ext p
        simp [U]
        omega
      rw [heq, MeasureTheory.measure_preimage_add]
    have hdisj1 : Disjoint (U (-1)) (U 0) := by
      rw [Set.disjoint_left]
      intro p h1 h2
      simp only [U, Set.mem_prod, Set.mem_singleton_iff] at h1 h2
      omega
    have hdisj2 : Disjoint (U (-1) ∪ U 0) (U 1) := by
      rw [Set.disjoint_left]
      intro p h1 h2
      simp only [U, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff] at h1 h2
      omega
    have hmeas_U : ∀ k : ℤ, MeasurableSet (U k) := fun k =>
      MeasurableSet.univ.prod (MeasurableSet.singleton k)
    have hval_mid : ∀ r : ℝ, 1 < r → r < 2 →
        μ (Metric.ball (0 : AddCircle (1 : ℝ) × ℤ) r) = 3 * μ (U 0) := by
      intro r hr1 hr2
      rw [hball_mid r hr1 hr2, MeasureTheory.measure_union hdisj2 (hmeas_U 1),
        MeasureTheory.measure_union hdisj1 (hmeas_U 0), hU_trans (-1), hU_trans 1]
      ring
    have htend : Filter.Tendsto (fun r : ℝ => μ (Metric.ball (0 : AddCircle (1 : ℝ) × ℤ) r))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (μ (Metric.ball (0 : AddCircle (1 : ℝ) × ℤ) 1))) :=
      hcont.continuousAt.continuousWithinAt
    have hev : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Ioi 1),
        μ (Metric.ball (0 : AddCircle (1 : ℝ) × ℤ) r) = 3 * μ (U 0) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with r hr
      exact hval_mid r hr.1 hr.2
    have hlim : Filter.Tendsto (fun _ : ℝ => 3 * μ (U 0))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (μ (U 0))) := by
      have h1 := htend.congr' hev
      rwa [hball1] at h1
    have heq3 : 3 * μ (U 0) = μ (U 0) := tendsto_const_nhds_iff.mp hlim
    have hne : μ (U 0) ≠ 0 := hU0_pos.ne'
    have hne_top : μ (U 0) ≠ ⊤ := hU0_lt_top.ne
    have htoReal : 3 * (μ (U 0)).toReal = (μ (U 0)).toReal := by
      have := congrArg ENNReal.toReal heq3
      simpa [ENNReal.toReal_mul] using this
    have hpos_real : 0 < (μ (U 0)).toReal := ENNReal.toReal_pos hne hne_top
    linarith
