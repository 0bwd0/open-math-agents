import OMAStatements.S_mo_297267

open Set Polynomial Function Topology OMA.S_mo_297267

private lemma card_preimage_eq {p : ℂ[X]} (hn : 0 < p.natDegree)
    (hcrit : ∀ z, p.eval z ∈ complexSegment → p.derivative.eval z ≠ 0)
    {w : ℂ} (hw : w ∈ complexSegment) :
    (p - C w).roots.toFinset.card = p.natDegree := by
  let q := p - C w
  have hdeg : q.natDegree = p.natDegree := by
    rw [natDegree_sub_C]
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have hnodup : q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    rw [Polynomial.count_roots]
    by_contra hgt
    have hle : 2 ≤ q.rootMultiplicity a := by omega
    have hdvd : (X - C a) ^ 2 ∣ q :=
      (pow_dvd_pow (X - C a) hle).trans (pow_rootMultiplicity_dvd q a)
    rcases hdvd with ⟨r, hr⟩
    have hderiv_eval : q.derivative.eval a = 0 := by
      rw [hr]
      simp [derivative_mul, derivative_pow]
    have ha_root : q.IsRoot a := (rootMultiplicity_pos hq0).mp (by omega)
    have hpa : p.eval a = w := by
      simpa [q, IsRoot, eval_sub, eval_C, sub_eq_zero] using ha_root
    have hder : p.derivative.eval a = 0 := by
      simpa [q, derivative_sub, derivative_C] using hderiv_eval
    exact hcrit a (hpa ▸ hw) hder
  rw [Multiset.toFinset_card_of_nodup hnodup]
  have hsplits : q.Splits := IsAlgClosed.splits q
  rw [← hsplits.natDegree_eq_card_roots, hdeg]

private lemma local_branches {p : ℂ[X]} (hn : 0 < p.natDegree)
    (hcrit : ∀ z, p.eval z ∈ complexSegment → p.derivative.eval z ≠ 0)
    {b : ℝ} (hb : b ∈ realSegment) :
    ∃ δ : ℝ, 0 < δ ∧
      ∃ s : Fin p.natDegree → Ioo (b - δ) (b + δ) → ℂ,
        (∀ i, Continuous (s i)) ∧
        (∀ i t, p.eval (s i t) = (t.1 : ℂ)) ∧
        (∀ t i j, i ≠ j → s i t ≠ s j t) := by
  classical
  let w : ℂ := b
  have hw : w ∈ complexSegment := ⟨b, hb, rfl⟩
  let R := (p - C w).roots.toFinset
  have hRcard : R.card = p.natDegree := card_preimage_eq hn hcrit hw
  let enum : Fin p.natDegree ≃ R :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hRcard)).symm
  let z₀ : Fin p.natDegree → ℂ := fun i => (enum i).1
  have hz₀_eval : ∀ i, p.eval (z₀ i) = w := by
    intro i
    have hmem : z₀ i ∈ (p - C w).roots := Multiset.mem_toFinset.mp (enum i).2
    have hroot := (mem_roots (by
      intro h0
      have : (p - C w).natDegree = 0 := by rw [h0, natDegree_zero]
      rw [natDegree_sub_C] at this
      omega)).mp hmem
    simpa [IsRoot, eval_sub, eval_C, sub_eq_zero] using hroot
  have hz₀_inj : Function.Injective z₀ := fun i j hij => enum.injective (Subtype.ext hij)
  have hderiv : ∀ i, HasStrictDerivAt (fun x => p.eval x) (p.derivative.eval (z₀ i)) (z₀ i) :=
    fun i => p.hasStrictDerivAt (z₀ i)
  have hderiv_ne : ∀ i, p.derivative.eval (z₀ i) ≠ 0 :=
    fun i => hcrit (z₀ i) (hz₀_eval i ▸ hw)
  let f' : Fin p.natDegree → (ℂ ≃L[ℂ] ℂ) := fun i =>
    ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.toSpanSingleton ℂ (p.derivative.eval (z₀ i)))
      (ContinuousLinearMap.toSpanSingleton ℂ (p.derivative.eval (z₀ i))⁻¹)
      (fun x => by simp [mul_assoc, mul_inv_cancel₀ (hderiv_ne i)])
      (fun x => by simp [mul_assoc, inv_mul_cancel₀ (hderiv_ne i)])
  have hfderiv : ∀ i, HasStrictFDerivAt (fun x => p.eval x) (↑(f' i) : ℂ →L[ℂ] ℂ) (z₀ i) :=
    fun i => (hderiv i).hasStrictFDerivAt
  let φ : Fin p.natDegree → OpenPartialHomeomorph ℂ ℂ := fun i =>
    (hfderiv i).toOpenPartialHomeomorph (fun x => p.eval x)
  have hopen_tgt : ∀ i, IsOpen (φ i).target ∧ w ∈ (φ i).target := by
    intro i
    refine ⟨(φ i).open_target, ?_⟩
    rw [← hz₀_eval i]
    exact (φ i).map_source (hfderiv i).mem_toOpenPartialHomeomorph_source
  have hball_i : ∀ i, ∃ δi : ℝ, 0 < δi ∧ Metric.ball w δi ⊆ (φ i).target := by
    intro i
    exact Metric.isOpen_iff.mp (hopen_tgt i).1 w (hopen_tgt i).2
  choose δi hδi_pos hδi_sub using hball_i
  -- Also ensure images stay near z₀ i so they are pairwise disjoint!
  have hsep : ∃ ε : ℝ, 0 < ε ∧ ∀ i j, i ≠ j → Disjoint (Metric.ball (z₀ i) ε) (Metric.ball (z₀ j) ε) := by
    by_cases hn1 : p.natDegree ≤ 1
    · refine ⟨1, zero_lt_one, fun i j hij => False.elim (hij (Fin.ext (by omega)))⟩
    · let pairs := Finset.univ.filter (fun q : Fin p.natDegree × Fin p.natDegree => q.1 ≠ q.2)
      have hne : pairs.Nonempty := by
        refine ⟨(⟨0, hn⟩, ⟨1, by omega⟩), ?_⟩
        simp [pairs, Fin.ext_iff]
      let dmin := pairs.inf' hne (fun q => dist (z₀ q.1) (z₀ q.2))
      have hdmin_pos : 0 < dmin := by
        rw [Finset.lt_inf'_iff]
        rintro ⟨i, j⟩ hq
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact dist_pos.mpr (fun h => hq (hz₀_inj h))
      refine ⟨dmin / 2, half_pos hdmin_pos, fun i j hij => ?_⟩
      apply Metric.ball_disjoint_ball
      have hmem : (i, j) ∈ pairs := by simp [pairs, hij]
      have hle : dmin ≤ dist (z₀ i) (z₀ j) := Finset.inf'_le _ hmem
      linarith
  rcases hsep with ⟨ε, hε_pos, hε_disj⟩
  have hcont_at : ∀ i, ContinuousAt (φ i).symm w := by
    intro i
    exact ((φ i).continuousOn_invFun).continuousAt ((hopen_tgt i).1.mem_nhds (hopen_tgt i).2)
  have hval_at : ∀ i, (φ i).symm w = z₀ i := by
    intro i
    rw [← hz₀_eval i]
    exact (φ i).left_inv (hfderiv i).mem_toOpenPartialHomeomorph_source
  have hball_eps : ∀ i, ∃ ri : ℝ, 0 < ri ∧ ∀ u ∈ Metric.ball w ri, (φ i).symm u ∈ Metric.ball (z₀ i) ε := by
    intro i
    have hnhds : Metric.ball (z₀ i) ε ∈ 𝓝 ((φ i).symm w) := by
      rw [hval_at i]
      exact Metric.ball_mem_nhds (z₀ i) hε_pos
    exact Metric.mem_nhds_iff.mp ((hcont_at i).preimage_mem_nhds hnhds)
  choose ri hri_pos hri_sub using hball_eps
  let δ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (fun i : Fin p.natDegree => min (δi i) (ri i))
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact lt_min (hδi_pos i) (hri_pos i)
  refine ⟨δ, hδ_pos, fun i t => (φ i).symm (t.1 : ℂ), ?_, ?_, ?_⟩
  · intro i
    have hmaps : MapsTo (fun t : Ioo (b - δ) (b + δ) => (t.1 : ℂ)) univ (φ i).target := by
      intro t _
      apply hδi_sub i
      rw [Metric.mem_ball, Complex.dist_eq]
      have hsub : ((t.1 : ℂ) - w) = ((t.1 - b : ℝ) : ℂ) := by simp [w]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      have hδle : δ ≤ δi i := le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (min_le_left _ _)
      rcases t.2 with ⟨ht1, ht2⟩
      rw [abs_lt]
      constructor <;> linarith
    exact ((φ i).continuousOn_invFun.comp_continuous
      (Complex.continuous_ofReal.comp continuous_subtype_val) (fun t => hmaps (mem_univ t)))
  · intro i t
    have ht_mem : (t.1 : ℂ) ∈ (φ i).target := by
      apply hδi_sub i
      rw [Metric.mem_ball, Complex.dist_eq]
      have hsub : ((t.1 : ℂ) - w) = ((t.1 - b : ℝ) : ℂ) := by simp [w]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      have hδle : δ ≤ δi i := le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (min_le_left _ _)
      rcases t.2 with ⟨ht1, ht2⟩
      rw [abs_lt]
      constructor <;> linarith
    exact (φ i).right_inv ht_mem
  · intro t i j hij heq
    have hin : ∀ k, (φ k).symm (t.1 : ℂ) ∈ Metric.ball (z₀ k) ε := by
      intro k
      apply hri_sub k
      rw [Metric.mem_ball, Complex.dist_eq]
      have hsub : ((t.1 : ℂ) - w) = ((t.1 - b : ℝ) : ℂ) := by simp [w]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      have hδle : δ ≤ ri k := le_trans (Finset.inf'_le _ (Finset.mem_univ k)) (min_le_right _ _)
      rcases t.2 with ⟨ht1, ht2⟩
      rw [abs_lt]
      constructor <;> linarith
    exact (Set.disjoint_left.mp (hε_disj i j hij) (hin i)) (by dsimp at heq; rw [heq]; exact hin j)

private lemma global_branches {p : ℂ[X]} (hn : 0 < p.natDegree)
    (hcrit : ∀ z, p.eval z ∈ complexSegment → p.derivative.eval z ≠ 0) :
    ∃ γ : Fin p.natDegree → realSegment → ℂ,
      (∀ i, Continuous (γ i)) ∧
      (∀ i t, p.eval (γ i t) = (t.1 : ℂ)) ∧
      (∀ t i j, i ≠ j → γ i t ≠ γ j t) := by
  classical
  let Good (b : ℝ) : Prop :=
    b ∈ realSegment ∧
    ∃ γ : Fin p.natDegree → Icc (-1) b → ℂ,
      (∀ i, Continuous (γ i)) ∧
      (∀ i t, p.eval (γ i t) = (t.1 : ℂ)) ∧
      (∀ t i j, i ≠ j → γ i t ≠ γ j t)
  let S : Set ℝ := {b | Good b}
  have hm1_mem : (-1 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
    have hcard : (-1 : ℂ) ∈ complexSegment := ⟨-1, ⟨le_rfl, by norm_num⟩, by simp⟩
    let R := (p - C (-1 : ℂ)).roots.toFinset
    have hRcard : R.card = p.natDegree := card_preimage_eq hn hcrit hcard
    let enum : Fin p.natDegree ≃ R :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hRcard)).symm
    refine ⟨fun i _ => (enum i).1, fun _ => continuous_const, fun i t => ?_, fun t i j hij heq => ?_⟩
    · have ht1 : t.1 = -1 := le_antisymm t.2.2 t.2.1
      rw [ht1]
      have hmem : (enum i).1 ∈ (p - C (-1 : ℂ)).roots := Multiset.mem_toFinset.mp (enum i).2
      have hroot := (mem_roots (by
        intro h0
        have : (p - C (-1 : ℂ)).natDegree = 0 := by rw [h0, natDegree_zero]
        rw [natDegree_sub_C] at this
        omega)).mp hmem
      simpa [IsRoot, eval_sub, eval_C, add_eq_zero_iff_eq_neg] using hroot
    · exact hij (enum.injective (Subtype.ext heq))
  have hSne : S.Nonempty := ⟨-1, hm1_mem⟩
  have hSbdd : BddAbove S := ⟨1, fun _ hb => hb.1.2⟩
  let B := sSup S
  have hBm1 : -1 ≤ B := le_csSup hSbdd hm1_mem
  have hB1 : B ≤ 1 := csSup_le hSne (fun _ hb => hb.1.2)
  have hBmem : B ∈ realSegment := ⟨hBm1, hB1⟩
  obtain ⟨δ, hδ_pos, s, hs_cont, hs_eval, hs_inj⟩ := local_branches hn hcrit hBmem
  have hextend : ∀ b₀ ∈ S, B - δ < b₀ → ∀ b₁, b₀ ≤ b₁ → b₁ < B + δ → b₁ ∈ realSegment → b₁ ∈ S := by
    intro b₀ ⟨hb₀_seg, γ₀, hγ₀_cont, hγ₀_eval, hγ₀_inj⟩ hb₀_gt b₁ hb₀b₁ hb₁_lt hb₁_seg
    refine ⟨hb₁_seg, ?_⟩
    have hb₀_in : b₀ ∈ Ioo (B - δ) (B + δ) := ⟨hb₀_gt, lt_of_le_of_lt (le_csSup hSbdd ⟨hb₀_seg, γ₀, hγ₀_cont, hγ₀_eval, hγ₀_inj⟩) (by linarith)⟩
    have hmatch : ∀ i : Fin p.natDegree, ∃ j : Fin p.natDegree,
        γ₀ i ⟨b₀, hb₀_seg.1, le_rfl⟩ = s j ⟨b₀, hb₀_in⟩ := by
      intro i
      have hb₀_c : (b₀ : ℂ) ∈ complexSegment := ⟨b₀, hb₀_seg, rfl⟩
      let R := (p - C (b₀ : ℂ)).roots.toFinset
      have hRcard : R.card = p.natDegree := card_preimage_eq hn hcrit hb₀_c
      let f : Fin p.natDegree → R := fun j =>
        ⟨s j ⟨b₀, hb₀_in⟩, Multiset.mem_toFinset.mpr ((mem_roots (by
          intro h0
          have : (p - C (b₀ : ℂ)).natDegree = 0 := by rw [h0, natDegree_zero]
          rw [natDegree_sub_C] at this
          omega)).mpr (by simp [IsRoot, hs_eval j ⟨b₀, hb₀_in⟩]))⟩
      have hfinj : Function.Injective f := fun j₁ j₂ hj => by
        by_contra hne
        exact hs_inj ⟨b₀, hb₀_in⟩ j₁ j₂ hne (congrArg Subtype.val hj)
      have hsurj : Function.Surjective f :=
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [R, hRcard]⟩).2
      have hmemR : γ₀ i ⟨b₀, hb₀_seg.1, le_rfl⟩ ∈ R := by
        refine Multiset.mem_toFinset.mpr ((mem_roots (by
          intro h0
          have : (p - C (b₀ : ℂ)).natDegree = 0 := by rw [h0, natDegree_zero]
          rw [natDegree_sub_C] at this
          omega)).mpr ?_)
        simp [IsRoot, hγ₀_eval i ⟨b₀, hb₀_seg.1, le_rfl⟩]
      obtain ⟨j, hj⟩ := hsurj ⟨γ₀ i ⟨b₀, hb₀_seg.1, le_rfl⟩, hmemR⟩
      exact ⟨j, (congrArg Subtype.val hj).symm⟩
    choose f hf using hmatch
    have hfinj : Function.Injective f := by
      intro i₁ i₂ heq
      by_contra hne
      have h1 := hf i₁
      have h2 := hf i₂
      rw [heq] at h1
      exact hγ₀_inj ⟨b₀, hb₀_seg.1, le_rfl⟩ i₁ i₂ hne (h1.trans h2.symm)
    let γ₁ : Fin p.natDegree → Icc (-1) b₁ → ℂ := fun i t =>
      if ht : t.1 ≤ b₀ then γ₀ i ⟨t.1, t.2.1, ht⟩ else s (f i) ⟨t.1, by
        have htgt : b₀ < t.1 := not_le.mp ht
        exact ⟨lt_trans hb₀_gt htgt, lt_of_le_of_lt t.2.2 hb₁_lt⟩⟩
    refine ⟨γ₁, ?_, ?_, ?_⟩
    · intro i
      rw [continuous_iff_continuousAt]
      intro t
      let A1 : Set (Icc (-1) b₁) := {u | u.1 ≤ b₀}
      let A2 : Set (Icc (-1) b₁) := {u | b₀ ≤ u.1}
      have hA1_closed : IsClosed A1 := isClosed_le continuous_subtype_val continuous_const
      have hA2_closed : IsClosed A2 := isClosed_le continuous_const continuous_subtype_val
      have hunion : A1 ∪ A2 = Set.univ := by
        ext u; simp [A1, A2, le_total]
      have hcont1 : ContinuousOn (γ₁ i) A1 := by
        have heq1 : Set.EqOn (γ₁ i) (fun u : Icc (-1) b₁ =>
            if hu : u.1 ≤ b₀ then γ₀ i ⟨u.1, u.2.1, hu⟩ else 0) A1 := by
          intro u hu
          simp [γ₁, show u.1 ≤ b₀ from hu]
        have hcont_sub : ContinuousOn (fun u : Icc (-1) b₁ => γ₀ i ⟨min u.1 b₀,
            ⟨le_min u.2.1 hb₀_seg.1, min_le_right _ _⟩⟩) A1 := by
          refine Continuous.continuousOn ?_
          refine (hγ₀_cont i).comp ?_
          exact Continuous.subtype_mk (continuous_subtype_val.min continuous_const) _
        refine ContinuousOn.congr hcont_sub ?_
        intro u hu
        have hu' : u.1 ≤ b₀ := hu
        simp only [γ₁, hu', ↓reduceDIte]
        congr 1
        ext
        simp [min_eq_left hu']
      have hcont2 : ContinuousOn (γ₁ i) A2 := by
        have hcont_sub : ContinuousOn (fun u : Icc (-1) b₁ => s (f i) ⟨max u.1 b₀,
            ⟨lt_of_lt_of_le hb₀_gt (le_max_right _ _),
             max_lt_iff.mpr ⟨lt_of_le_of_lt u.2.2 hb₁_lt, hb₀_in.2⟩⟩⟩) A2 := by
          refine Continuous.continuousOn ?_
          refine (hs_cont (f i)).comp ?_
          exact Continuous.subtype_mk (continuous_subtype_val.max continuous_const) _
        refine ContinuousOn.congr hcont_sub ?_
        intro u hu
        have hu' : b₀ ≤ u.1 := hu
        by_cases hle : u.1 ≤ b₀
        · have hub : u.1 = b₀ := le_antisymm hle hu'
          simp only [γ₁, hle, ↓reduceDIte]
          have hsub1 : (⟨u.1, u.2.1, hle⟩ : Icc (-1) b₀) = ⟨b₀, hb₀_seg.1, le_rfl⟩ := by
            ext; exact hub
          have hsub2 : (⟨max u.1 b₀,
              ⟨lt_of_lt_of_le hb₀_gt (le_max_right _ _),
               max_lt_iff.mpr ⟨lt_of_le_of_lt u.2.2 hb₁_lt, hb₀_in.2⟩⟩⟩ : Ioo (B - δ) (B + δ)) =
              ⟨b₀, hb₀_in⟩ := by
            ext; simp [hub]
          rw [hsub1, hsub2, hf i]
        · simp only [γ₁, hle, ↓reduceDIte]
          congr 1
          ext
          simp [max_eq_left hu']
      have hcont_univ : ContinuousOn (γ₁ i) univ := by
        rw [← hunion]
        exact hcont1.union_of_isClosed hcont2 hA1_closed hA2_closed
      exact (continuousOn_univ.mp hcont_univ).continuousAt
    · intro i t
      dsimp [γ₁]
      split_ifs
      · exact hγ₀_eval i _
      · exact hs_eval (f i) _
    · intro t i j hij heq
      dsimp [γ₁] at heq
      split_ifs at heq
      · exact hγ₀_inj _ i j hij heq
      · exact hs_inj _ (f i) (f j) (fun h => hij (hfinj h)) heq
  have hB_one : B = 1 := by
    by_contra hne
    have hBlt : B < 1 := lt_of_le_of_ne hB1 hne
    let b₁ := min 1 (B + δ / 2)
    have hb₁_gt : B < b₁ := lt_min hBlt (by linarith)
    have hb₁_lt : b₁ < B + δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hb₁_seg : b₁ ∈ realSegment := ⟨le_trans hBm1 hb₁_gt.le, min_le_left _ _⟩
    have hb₁_in_S : b₁ ∈ S := by
      by_cases hB_eq : B = -1
      · refine hextend (-1) hm1_mem (by linarith) b₁ ?_ hb₁_lt hb₁_seg
        linarith
      · have hBgt : -1 < B := lt_of_le_of_ne hBm1 (Ne.symm hB_eq)
        obtain ⟨b₀, hb₀S, hb₀_gt⟩ := exists_lt_of_lt_csSup hSne (show max (-1) (B - δ / 2) < B by
          exact max_lt hBgt (by linarith))
        have hb₀_le : b₀ ≤ B := le_csSup hSbdd hb₀S
        have hb₀_gt' : B - δ < b₀ := by
          have := lt_of_le_of_lt (le_max_right (-1) (B - δ / 2)) hb₀_gt
          linarith
        exact hextend b₀ hb₀S hb₀_gt' b₁ (le_trans hb₀_le hb₁_gt.le) hb₁_lt hb₁_seg
    exact not_lt_of_ge (le_csSup hSbdd hb₁_in_S) hb₁_gt
  have h1_in_S : (1 : ℝ) ∈ S := by
    by_cases hmem : (1 : ℝ) ∈ S
    · exact hmem
    · obtain ⟨b₀, hb₀S, hb₀_gt⟩ := exists_lt_of_lt_csSup hSne (show max (-1) (1 - δ / 2) < B by
        rw [hB_one]; exact max_lt (by norm_num) (by linarith))
      have hb₀_le : b₀ ≤ 1 := hb₀S.1.2
      have hb₀_gt' : B - δ < b₀ := by
        have := lt_of_le_of_lt (le_max_right (-1) (1 - δ / 2)) hb₀_gt
        rw [hB_one]; linarith
      exact hextend b₀ hb₀S hb₀_gt' 1 hb₀_le (by rw [hB_one]; linarith) ⟨by norm_num, le_rfl⟩
  exact h1_in_S.2

theorem OMA.solution : type_of% @OMA.S_mo_297267.main := by
  intro p hcrit
  by_cases hn0 : p.natDegree = 0
  · have hderiv0 : p.derivative = 0 := by rw [eq_C_of_natDegree_eq_zero hn0, derivative_C]
    have hempty : IsEmpty (preimageSegment p) := by
      refine ⟨fun ⟨z, hz⟩ => hcrit z hz ?_⟩
      simp [hderiv0]
    rw [hn0]
    refine ⟨⟨?_⟩, fun z => False.elim (hempty.false z)⟩
    have hbot : ∀ c : ConnectedComponents (preimageSegment p), False := fun c =>
      Quotient.inductionOn c (fun z => hempty.false z)
    have : IsEmpty (ConnectedComponents (preimageSegment p)) := ⟨hbot⟩
    exact Equiv.equivOfIsEmpty (ConnectedComponents (preimageSegment p)) (Fin 0)
  · have hn : 0 < p.natDegree := Nat.pos_of_ne_zero hn0
    obtain ⟨γ, hγ_cont, hγ_eval, hγ_inj⟩ := global_branches hn hcrit
    let toFun : Fin p.natDegree × realSegment → preimageSegment p :=
      fun ⟨i, t⟩ => ⟨γ i t, t.1, t.2, (hγ_eval i t).symm⟩
    have hcont : Continuous toFun := by
      refine Continuous.subtype_mk ?_ _
      rw [continuous_iff_continuousAt]
      intro ⟨i, t⟩
      have hopen : IsOpen ({i} ×ˢ (univ : Set realSegment)) :=
        (isOpen_discrete _).prod isOpen_univ
      have hcont_on : ContinuousOn (fun x : Fin p.natDegree × realSegment => γ x.1 x.2)
          ({i} ×ˢ univ) := by
        have heq : EqOn (fun x : Fin p.natDegree × realSegment => γ x.1 x.2)
            (fun x : Fin p.natDegree × realSegment => γ i x.2) ({i} ×ˢ univ) := by
          rintro ⟨j, s⟩ ⟨hj, _⟩
          simp only [mem_singleton_iff] at hj
          subst hj; rfl
        exact ContinuousOn.congr ((hγ_cont i).comp continuous_snd).continuousOn heq
      exact hcont_on.continuousAt (hopen.mem_nhds ⟨mem_singleton i, mem_univ t⟩)
    have hbij : Function.Bijective toFun := by
      constructor
      · rintro ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ heq
        have hz : γ i₁ t₁ = γ i₂ t₂ := congrArg Subtype.val heq
        have ht : (t₁.1 : ℂ) = (t₂.1 : ℂ) := by
          rw [← hγ_eval i₁ t₁, ← hγ_eval i₂ t₂, hz]
        have ht' : t₁ = t₂ := Subtype.ext (Complex.ofReal_injective ht)
        subst ht'
        by_contra hne
        have hine : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
        exact hγ_inj t₁ i₁ i₂ hine hz
      · rintro ⟨z, t, ht, hpz⟩
        have htc : (t : ℂ) ∈ complexSegment := ⟨t, ht, rfl⟩
        let R := (p - C (t : ℂ)).roots.toFinset
        have hRcard : R.card = p.natDegree := card_preimage_eq hn hcrit htc
        let f : Fin p.natDegree → R := fun i =>
          ⟨γ i ⟨t, ht⟩, Multiset.mem_toFinset.mpr ((mem_roots (by
            intro h0
            have : (p - C (t : ℂ)).natDegree = 0 := by rw [h0, natDegree_zero]
            rw [natDegree_sub_C] at this
            omega)).mpr (by simp [IsRoot, hγ_eval i ⟨t, ht⟩]))⟩
        have hfinj : Function.Injective f := fun i j hij => by
          by_contra hne
          exact hγ_inj ⟨t, ht⟩ i j hne (congrArg Subtype.val hij)
        have hbij_f : Function.Bijective f :=
          (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [R, hRcard]⟩
        have hsurj : Function.Surjective f := hbij_f.2
        have hzR : z ∈ R := Multiset.mem_toFinset.mpr ((mem_roots (by
          intro h0
          have : (p - C (t : ℂ)).natDegree = 0 := by rw [h0, natDegree_zero]
          rw [natDegree_sub_C] at this
          omega)).mpr (by simp [IsRoot, hpz]))
        obtain ⟨i, hi⟩ := hsurj ⟨z, hzR⟩
        refine ⟨⟨i, ⟨t, ht⟩⟩, ?_⟩
        dsimp [toFun]
        exact Subtype.ext (show γ i ⟨t, ht⟩ = z from congrArg Subtype.val hi)
    have : CompactSpace realSegment := isCompact_iff_compactSpace.mp isCompact_Icc
    let e : (Fin p.natDegree × realSegment) ≃ₜ preimageSegment p :=
      hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toFun hbij)
    have : ConnectedSpace realSegment :=
      Subtype.connectedSpace (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1))
    have hfst_const : ∀ {a b : Fin p.natDegree × realSegment},
        b ∈ connectedComponent a → a.1 = b.1 := by
      intro a b hb
      have hclopen : IsClopen (Prod.fst ⁻¹' {a.1} : Set (Fin p.natDegree × realSegment)) :=
        (isClopen_discrete {a.1}).preimage continuous_fst
      have hsub := hclopen.connectedComponent_subset (mem_singleton a.1)
      exact (hsub hb).symm
    have hcomp_prod : ∀ i : Fin p.natDegree, ∀ t₁ t₂ : realSegment,
        connectedComponent (i, t₁) = connectedComponent (i, t₂) := by
      intro i t₁ t₂
      have hconn : IsConnected ({i} ×ˢ (univ : Set realSegment)) :=
        isConnected_singleton.prod isConnected_univ
      have hsub := hconn.isPreconnected.subset_connectedComponent
        (show (i, t₁) ∈ {i} ×ˢ (univ : Set realSegment) from ⟨mem_singleton i, mem_univ t₁⟩)
      exact connectedComponent_eq (hsub ⟨mem_singleton i, mem_univ t₂⟩)
    have hcomp_eq : ∀ {x y : preimageSegment p},
        y ∈ connectedComponent x ↔ (e.symm y).1 = (e.symm x).1 := by
      intro x y
      constructor
      · intro hy
        have him : e.symm y ∈ connectedComponent (e.symm x) :=
          e.symm.continuous.image_connectedComponent_subset x (mem_image_of_mem e.symm hy)
        exact (hfst_const him).symm
      · intro h1
        have heq : connectedComponent (e.symm x) = connectedComponent (e.symm y) := by
          have hx : e.symm x = ((e.symm x).1, (e.symm x).2) := rfl
          have hy : e.symm y = ((e.symm x).1, (e.symm y).2) := Prod.ext h1 rfl
          rw [hx, hy]
          exact hcomp_prod _ _ _
        have hy' : e.symm y ∈ connectedComponent (e.symm x) := by
          rw [heq]; exact mem_connectedComponent
        have him := e.continuous.image_connectedComponent_subset (e.symm x) (mem_image_of_mem e hy')
        simpa using him
    refine ⟨⟨?_⟩, fun z => ⟨?_⟩⟩
    · let t₀ : realSegment := ⟨0, by norm_num, by norm_num⟩
      refine
        { toFun := Quotient.lift (fun z => (e.symm z).1) (fun x y hxy => by
            have hy : y ∈ connectedComponent x := by
              change connectedComponent x = connectedComponent y at hxy
              rw [hxy]; exact mem_connectedComponent
            exact (hcomp_eq.mp hy).symm)
          invFun := fun i => ConnectedComponents.mk (e (i, t₀))
          left_inv := fun c => by
            induction c using Quotient.inductionOn' with
            | h x =>
              apply ConnectedComponents.coe_eq_coe.mpr
              exact (connectedComponent_eq (hcomp_eq.mpr (by simp))).symm
          right_inv := fun i => by
            change (e.symm (e (i, t₀))).1 = i
            simp }
    · let i₀ := (e.symm z).1
      refine
        { toFun := fun y => (e.symm y.1).2
          invFun := fun t => ⟨e (i₀, t), (hcomp_eq.mpr (by simp [i₀]))⟩
          left_inv := fun ⟨y, hy⟩ => by
            have hy1 : (e.symm y).1 = i₀ := hcomp_eq.mp hy
            apply Subtype.ext
            apply e.symm.injective
            simp only [e.symm_apply_apply]
            exact Prod.ext hy1.symm rfl
          right_inv := fun t => by simp
          continuous_toFun := continuous_snd.comp (e.symm.continuous.comp continuous_subtype_val)
          continuous_invFun := Continuous.subtype_mk
            (e.continuous.comp (continuous_const.prodMk continuous_id)) _ }
