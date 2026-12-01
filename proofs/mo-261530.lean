import OMAStatements.S_mo_261530

open OMA.S_mo_261530

private def evalT (t : ℤ × ℤ × ℤ) (p : ℝ × ℝ) : ℝ :=
  (t.1 : ℝ) * p.1 + (t.2.1 : ℝ) * p.2 + (t.2.2 : ℝ)

private lemma ncard_extremePoints_Icc_prod {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    (Set.extremePoints ℝ (Set.Icc a b ×ˢ Set.Icc c d)).ncard = 4 := by
  rw [extremePoints_prod, Set.extremePoints_Icc hab.le, Set.extremePoints_Icc hcd.le]
  have h1 : ({a, b} : Set ℝ) ×ˢ ({c, d} : Set ℝ) =
      ({(a, c), (a, d), (b, c), (b, d)} : Set (ℝ × ℝ)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    tauto
  rw [h1]
  have hne1 : (a, c) ∉ ({(a, d), (b, c), (b, d)} : Set (ℝ × ℝ)) := by
    simp [hab.ne, hcd.ne]
  have hne2 : (a, d) ∉ ({(b, c), (b, d)} : Set (ℝ × ℝ)) := by
    simp [hab.ne, hcd.ne]
  have hne3 : (b, c) ∉ ({(b, d)} : Set (ℝ × ℝ)) := by
    simp [hcd.ne]
  rw [Set.ncard_insert_of_notMem hne1, Set.ncard_insert_of_notMem hne2,
    Set.ncard_insert_of_notMem hne3, Set.ncard_singleton]

private lemma border_mem_iff (q : ℝ × ℝ) :
    q ∈ border ↔ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
      q ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
  rw [border, frontier, closure_prod_eq, interior_prod_eq, closure_Icc, interior_Icc]
  rfl

private lemma farey_of_mem_Ioo {m n : ℕ} {a b c : ℤ} (hab : a ≠ 0 ∨ b ≠ 0)
    (ha : |a| ≤ (m : ℤ)) (hb : |b| ≤ (n : ℤ))
    (hq : ∃ q ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
      (a : ℝ) * q.1 + (b : ℝ) * q.2 + (c : ℝ) = 0) :
    IsFareyLine m n {q : ℝ × ℝ | (a : ℝ) * q.1 + (b : ℝ) * q.2 + (c : ℝ) = 0} := by
  refine ⟨a, b, c, hab, ha, hb, rfl, ?_⟩
  obtain ⟨q, hq_mem, hq_eq⟩ := hq
  let L : Set (ℝ × ℝ) := {p | (a : ℝ) * p.1 + (b : ℝ) * p.2 + (c : ℝ) = 0}
  let d : ℝ × ℝ := (-(b : ℝ), (a : ℝ))
  have hd_ne : d ≠ 0 := by
    intro h0
    have h1 := congr_arg Prod.fst h0
    have h2 := congr_arg Prod.snd h0
    simp only [d, Prod.fst_zero, Prod.snd_zero, neg_eq_zero, Int.cast_eq_zero] at h1 h2
    rcases hab with ha0 | hb0
    · exact ha0 h2
    · exact hb0 h1
  let φ : ℝ → ℝ × ℝ := fun t => (q.1 + t * d.1, q.2 + t * d.2)
  have hφ_L : ∀ t : ℝ, φ t ∈ L := by
    intro t
    change (a : ℝ) * (q.1 + t * (-(b : ℝ))) + (b : ℝ) * (q.2 + t * (a : ℝ)) + (c : ℝ) = 0
    linarith
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ heq
    have h1 := congr_arg Prod.fst heq
    have h2 := congr_arg Prod.snd heq
    dsimp [φ] at h1 h2
    by_cases hd1 : d.1 = 0
    · have hd2 : d.2 ≠ 0 := fun h => hd_ne (Prod.ext hd1 h)
      exact mul_right_cancel₀ hd2 (by linarith)
    · exact mul_right_cancel₀ hd1 (by linarith)
  let Kbox : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hKbox_closed : IsClosed Kbox := isClosed_Icc.prod isClosed_Icc
  have hφ_cont : Continuous φ :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  let S_pos : Set ℝ := {t : ℝ | 0 ≤ t ∧ φ t ∈ Kbox}
  have hS_pos_ne : S_pos.Nonempty :=
    ⟨0, le_rfl, by
      simp only [φ, Kbox, Set.mem_prod, Set.mem_Icc, zero_mul, add_zero]
      exact ⟨⟨hq_mem.1.1.le, hq_mem.1.2.le⟩, ⟨hq_mem.2.1.le, hq_mem.2.2.le⟩⟩⟩
  have hS_pos_bdd : BddAbove S_pos := by
    have hnorm : 0 < max |d.1| |d.2| := lt_max_iff.mpr (by
      by_cases h : d.1 = 0
      · right; exact abs_pos.mpr (fun h2 => hd_ne (Prod.ext h h2))
      · left; exact abs_pos.mpr h)
    refine ⟨2 / max |d.1| |d.2|, fun t ht => ?_⟩
    rcases ht with ⟨ht0, ht1, ht2⟩
    by_cases hd1 : |d.1| ≥ |d.2|
    · have hmax : max |d.1| |d.2| = |d.1| := max_eq_left hd1
      have hpos1 : 0 < |d.1| := hmax ▸ hnorm
      have hdist : |t * d.1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [ht1.1, ht1.2, hq_mem.1.1, hq_mem.1.2]
      rw [abs_mul, abs_of_nonneg ht0] at hdist
      rw [hmax, le_div_iff₀ hpos1]
      linarith
    · have hd1' : |d.1| < |d.2| := lt_of_not_ge hd1
      have hmax : max |d.1| |d.2| = |d.2| := max_eq_right hd1'.le
      have hpos2 : 0 < |d.2| := hmax ▸ hnorm
      have hdist : |t * d.2| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [ht2.1, ht2.2, hq_mem.2.1, hq_mem.2.2]
      rw [abs_mul, abs_of_nonneg ht0] at hdist
      rw [hmax, le_div_iff₀ hpos2]
      linarith
  have hS_pos_closed : IsClosed S_pos :=
    isClosed_Ici.inter (hKbox_closed.preimage hφ_cont)
  let t_pos := sSup S_pos
  have ht_pos_mem : t_pos ∈ S_pos := hS_pos_closed.csSup_mem hS_pos_ne hS_pos_bdd
  have ht_pos_pos : 0 < t_pos := by
    have h_open : IsOpen (φ ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) :=
      (isOpen_Ioo.prod isOpen_Ioo).preimage hφ_cont
    have h0_mem : (0 : ℝ) ∈ φ ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
      simpa [φ] using hq_mem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h_open 0 h0_mem
    have hmem_s : ε / 2 ∈ S_pos := by
      refine ⟨by linarith, ?_⟩
      have hsub := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (div_pos hε two_pos)]; linarith)
      exact ⟨⟨hsub.1.1.le, hsub.1.2.le⟩, ⟨hsub.2.1.le, hsub.2.2.le⟩⟩
    have := le_csSup hS_pos_bdd hmem_s
    linarith
  have ht_pos_border : φ t_pos ∈ border := by
    rw [border_mem_iff]
    refine ⟨ht_pos_mem.2, fun hIoo => ?_⟩
    have h_open : IsOpen (φ ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) :=
      (isOpen_Ioo.prod isOpen_Ioo).preimage hφ_cont
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h_open t_pos hIoo
    have hmem_s : t_pos + ε / 2 ∈ S_pos := by
      refine ⟨by linarith, ?_⟩
      have hsub := hball (by
        rw [Metric.mem_ball, Real.dist_eq, show t_pos + ε / 2 - t_pos = ε / 2 by ring,
          abs_of_pos (div_pos hε two_pos)]; linarith)
      exact ⟨⟨hsub.1.1.le, hsub.1.2.le⟩, ⟨hsub.2.1.le, hsub.2.2.le⟩⟩
    have := le_csSup hS_pos_bdd hmem_s
    linarith
  let S_neg : Set ℝ := {t : ℝ | t ≤ 0 ∧ φ t ∈ Kbox}
  have hS_neg_ne : S_neg.Nonempty :=
    ⟨0, le_rfl, by
      simp only [φ, Kbox, Set.mem_prod, Set.mem_Icc, zero_mul, add_zero]
      exact ⟨⟨hq_mem.1.1.le, hq_mem.1.2.le⟩, ⟨hq_mem.2.1.le, hq_mem.2.2.le⟩⟩⟩
  have hS_neg_bdd : BddBelow S_neg := by
    have hnorm : 0 < max |d.1| |d.2| := lt_max_iff.mpr (by
      by_cases h : d.1 = 0
      · right; exact abs_pos.mpr (fun h2 => hd_ne (Prod.ext h h2))
      · left; exact abs_pos.mpr h)
    refine ⟨-(2 / max |d.1| |d.2|), fun t ht => ?_⟩
    rcases ht with ⟨ht0, ht1, ht2⟩
    by_cases hd1 : |d.1| ≥ |d.2|
    · have hmax : max |d.1| |d.2| = |d.1| := max_eq_left hd1
      have hpos1 : 0 < |d.1| := hmax ▸ hnorm
      have hdist : |t * d.1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [ht1.1, ht1.2, hq_mem.1.1, hq_mem.1.2]
      rw [abs_mul, abs_of_nonpos ht0] at hdist
      rw [hmax, neg_le, le_div_iff₀ hpos1]
      linarith
    · have hd1' : |d.1| < |d.2| := lt_of_not_ge hd1
      have hmax : max |d.1| |d.2| = |d.2| := max_eq_right hd1'.le
      have hpos2 : 0 < |d.2| := hmax ▸ hnorm
      have hdist : |t * d.2| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [ht2.1, ht2.2, hq_mem.2.1, hq_mem.2.2]
      rw [abs_mul, abs_of_nonpos ht0] at hdist
      rw [hmax, neg_le, le_div_iff₀ hpos2]
      linarith
  have hS_neg_closed : IsClosed S_neg :=
    isClosed_Iic.inter (hKbox_closed.preimage hφ_cont)
  let t_neg := sInf S_neg
  have ht_neg_mem : t_neg ∈ S_neg := hS_neg_closed.csInf_mem hS_neg_ne hS_neg_bdd
  have ht_neg_neg : t_neg < 0 := by
    have h_open : IsOpen (φ ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) :=
      (isOpen_Ioo.prod isOpen_Ioo).preimage hφ_cont
    have h0_mem : (0 : ℝ) ∈ φ ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
      simpa [φ] using hq_mem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h_open 0 h0_mem
    have hmem_s : -(ε / 2) ∈ S_neg := by
      refine ⟨by linarith, ?_⟩
      have hsub := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg,
          abs_of_pos (div_pos hε two_pos)]; linarith)
      exact ⟨⟨hsub.1.1.le, hsub.1.2.le⟩, ⟨hsub.2.1.le, hsub.2.2.le⟩⟩
    have := csInf_le hS_neg_bdd hmem_s
    linarith
  have ht_neg_border : φ t_neg ∈ border := by
    rw [border_mem_iff]
    refine ⟨ht_neg_mem.2, fun hIoo => ?_⟩
    have h_open : IsOpen (φ ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) :=
      (isOpen_Ioo.prod isOpen_Ioo).preimage hφ_cont
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h_open t_neg hIoo
    have hmem_s : t_neg - ε / 2 ∈ S_neg := by
      refine ⟨by linarith, ?_⟩
      have hsub := hball (by
        rw [Metric.mem_ball, Real.dist_eq, show t_neg - ε / 2 - t_neg = -(ε / 2) by ring,
          abs_neg, abs_of_pos (div_pos hε two_pos)]; linarith)
      exact ⟨⟨hsub.1.1.le, hsub.1.2.le⟩, ⟨hsub.2.1.le, hsub.2.2.le⟩⟩
    have := csInf_le hS_neg_bdd hmem_s
    linarith
  have hne_pts : φ t_neg ≠ φ t_pos := fun h => absurd (hφ_inj h) (by linarith)
  have hsub_encard : ({φ t_neg, φ t_pos} : Set (ℝ × ℝ)) ⊆ L ∩ border := by
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨hφ_L t_neg, ht_neg_border⟩
    · exact ⟨hφ_L t_pos, ht_pos_border⟩
  calc (2 : ℕ∞) = ({φ t_neg, φ t_pos} : Set (ℝ × ℝ)).encard := by
        rw [Set.encard_pair hne_pts]
    _ ≤ (L ∩ border).encard := Set.encard_le_encard hsub_encard

private lemma faceRegion_zero_left {n : ℕ} (p : ℝ × ℝ) (hp : p ∈ faceRegion 0 n) :
    (Set.extremePoints ℝ (closure (connectedComponentIn (faceRegion 0 n) p))).ncard = 4 := by
  have hp_box : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := hp.1
  let cuts : Finset ℝ :=
    ((Finset.Icc (-n : ℤ) n).product (Finset.Icc (-n : ℤ) n)).image
      (fun vw => -(vw.2 : ℝ) / (vw.1 : ℝ)) |>.filter (fun y => y ∈ Set.Ioo (0 : ℝ) 1)
  have hface_eq : faceRegion 0 n = Set.Ioo (0 : ℝ) 1 ×ˢ (Set.Ioo (0 : ℝ) 1 \ (cuts : Set ℝ)) := by
    ext ⟨x, y⟩
    simp only [faceRegion, Set.mem_diff, Set.mem_prod, Set.mem_iUnion, not_exists]
    constructor
    · rintro ⟨hxy, hnoL⟩
      refine ⟨hxy.1, hxy.2, ?_⟩
      intro hy_cuts
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hy_cuts
      obtain ⟨⟨⟨v, w⟩, hvw, rfl⟩, hy_mem⟩ := hy_cuts
      have hv_bnd := Finset.mem_Icc.mp (Finset.mem_product.mp hvw).1
      by_cases hv0 : v = 0
      · subst hv0; simp at hy_mem
      · have hL : IsFareyLine 0 n {q : ℝ × ℝ | ((0 : ℤ) : ℝ) * q.1 + (v : ℝ) * q.2 + (w : ℝ) = 0} := by
          apply @farey_of_mem_Ioo 0 n 0 v w (Or.inr hv0) (by norm_num) (abs_le.mpr hv_bnd)
          refine ⟨(1/2, -(w : ℝ) / (v : ℝ)), ⟨⟨by norm_num, by norm_num⟩, hy_mem⟩, ?_⟩
          have hvR : (v : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hv0
          field_simp [hvR]; ring
        apply hnoL _ hL
        have hvR : (v : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hv0
        change ((0 : ℤ) : ℝ) * x + (v : ℝ) * (-(w : ℝ) / (v : ℝ)) + (w : ℝ) = 0
        field_simp [hvR]; ring
    · rintro ⟨hx, hy, hy_not⟩
      refine ⟨⟨hx, hy⟩, ?_⟩
      rintro L ⟨u, v, w, huv, hu0, hv0, rfl, hborder⟩ hmem
      have hu_eq : u = 0 := by rw [abs_le] at hu0; omega
      subst hu_eq
      have hv_ne : v ≠ 0 := huv.resolve_left (fun h => h rfl)
      have hvR : (v : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hv_ne
      simp only [Set.mem_setOf_eq, Int.cast_zero, zero_mul, zero_add] at hmem
      have hy_val : y = -(w : ℝ) / (v : ℝ) := by
        field_simp [hvR]; linarith
      have hw_bnd : |w| ≤ (n : ℤ) := by
        have hy_abs : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hv_abs : |(v : ℝ)| ≤ (n : ℝ) := by exact_mod_cast hv0
        have hwR : |(w : ℝ)| ≤ (n : ℝ) := by
          calc |(w : ℝ)| = |(v : ℝ)| * |y| := by
                have : (w : ℝ) = -(v : ℝ) * y := by linarith
                rw [this, abs_mul, abs_neg]
            _ ≤ (n : ℝ) * 1 := mul_le_mul hv_abs hy_abs (abs_nonneg _) (Nat.cast_nonneg n)
            _ = n := mul_one _
        exact_mod_cast hwR
      apply hy_not
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨(v, w), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hv0),
        Finset.mem_Icc.mpr (abs_le.mp hw_bnd)⟩, hy_val.symm⟩, hy⟩
  have hp_not_cuts : p.2 ∉ (cuts : Set ℝ) := by
    have hp' := hp
    rw [hface_eq] at hp'
    exact hp'.2.2
  let leftCuts : Set ℝ := {0} ∪ {y ∈ (cuts : Set ℝ) | y < p.2}
  let rightCuts : Set ℝ := {1} ∪ {y ∈ (cuts : Set ℝ) | p.2 < y}
  have hleft_fin : leftCuts.Finite := (Set.finite_singleton 0).union ((cuts.finite_toSet).subset (fun _ h => h.1))
  have hright_fin : rightCuts.Finite := (Set.finite_singleton 1).union ((cuts.finite_toSet).subset (fun _ h => h.1))
  let a : ℝ := sSup leftCuts
  let b : ℝ := sInf rightCuts
  have ha_mem : a ∈ leftCuts := hleft_fin.isClosed.csSup_mem ⟨0, Or.inl rfl⟩ hleft_fin.bddAbove
  have hb_mem : b ∈ rightCuts := hright_fin.isClosed.csInf_mem ⟨1, Or.inl rfl⟩ hright_fin.bddBelow
  have ha_lt : a < p.2 := by
    rcases ha_mem with ha0 | ⟨_, hlt⟩
    · rw [Set.mem_singleton_iff.mp ha0]; exact hp_box.2.1
    · exact hlt
  have hb_gt : p.2 < b := by
    rcases hb_mem with hb1 | ⟨_, hgt⟩
    · rw [Set.mem_singleton_iff.mp hb1]; exact hp_box.2.2
    · exact hgt
  have ha_ge0 : 0 ≤ a := le_csSup hleft_fin.bddAbove (Or.inl rfl)
  have hb_le1 : b ≤ 1 := csInf_le hright_fin.bddBelow (Or.inl rfl)
  let R : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo a b
  have hR_sub : R ⊆ faceRegion 0 n := by
    rw [hface_eq]
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨hx, ⟨by linarith [hy.1], by linarith [hy.2]⟩, fun hyc => ?_⟩
    rcases lt_trichotomy y p.2 with hlt | heq | hgt
    · have : y ≤ a := le_csSup hleft_fin.bddAbove (Or.inr ⟨hyc, hlt⟩)
      linarith [hy.1]
    · exact hp_not_cuts (heq ▸ hyc)
    · have : b ≤ y := csInf_le hright_fin.bddBelow (Or.inr ⟨hyc, hgt⟩)
      linarith [hy.2]
  have hR_open : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hR_conn : IsConnected R :=
    ⟨⟨(p.1, p.2), ⟨hp_box.1, ha_lt, hb_gt⟩⟩,
      (convex_Ioo 0 1).prod (convex_Ioo a b) |>.isPreconnected⟩
  have hcomp_eq : connectedComponentIn (faceRegion 0 n) p = R := by
    apply le_antisymm
    · have hR_closed_in : IsClosed {q : faceRegion 0 n | q.1 ∈ R} := by
        rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
        rintro ⟨⟨x, y⟩, hxy⟩ hy_not
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, R, Set.mem_prod, Set.mem_Ioo,
          not_and_or, not_lt] at hy_not
        have hxy' : x ∈ Set.Ioo 0 1 ∧ y ∈ Set.Ioo 0 1 ∧ y ∉ (cuts : Set ℝ) := by
          rw [hface_eq] at hxy; exact ⟨hxy.1, hxy.2.1, hxy.2.2⟩
        have hy_not' : y ≤ a ∨ b ≤ y := by
          rcases hy_not with (h | h) | (h | h)
          · linarith [hxy'.1.1]
          · linarith [hxy'.1.2]
          · left; exact h
          · right; exact h
        rcases hy_not' with hya | hyb
        · have hy_lt : y < a := by
            rcases eq_or_lt_of_le hya with rfl | hlt
            · exfalso
              rcases ha_mem with ha0 | ⟨hac, _⟩
              · exact absurd (Set.mem_singleton_iff.mp ha0) hxy'.2.1.1.ne'
              · exact hxy'.2.2 hac
            · exact hlt
          refine ⟨{q : faceRegion 0 n | q.1.2 < a}, fun q hq => ?_,
            (continuous_snd.comp continuous_subtype_val).isOpen_preimage _ isOpen_Iio, hy_lt⟩
          simp only [Set.mem_compl_iff, Set.mem_setOf_eq, R, Set.mem_prod, Set.mem_Ioo,
            not_and]
          intro _ hqa _
          change q.1.2 < a at hq
          linarith
        · have hy_gt : b < y := by
            rcases eq_or_lt_of_le hyb with rfl | hlt
            · exfalso
              rcases hb_mem with hb1 | ⟨hbc, _⟩
              · exact absurd (Set.mem_singleton_iff.mp hb1) hxy'.2.1.2.ne
              · exact hxy'.2.2 hbc
            · exact hlt
          refine ⟨{q : faceRegion 0 n | b < q.1.2}, fun q hq => ?_,
            (continuous_snd.comp continuous_subtype_val).isOpen_preimage _ isOpen_Ioi, hy_gt⟩
          simp only [Set.mem_compl_iff, Set.mem_setOf_eq, R, Set.mem_prod, Set.mem_Ioo,
            not_and]
          intro _ _ hqb
          change b < q.1.2 at hq
          linarith
      intro q hq
      have hconn_sub : connectedComponentIn (faceRegion 0 n) p ⊆ R := by
        have hp_in : (⟨p, hp⟩ : faceRegion 0 n) ∈ {q : faceRegion 0 n | q.1 ∈ R} :=
          ⟨hp_box.1, ha_lt, hb_gt⟩
        have h_clopen : IsClopen {q : faceRegion 0 n | q.1 ∈ R} :=
          ⟨hR_closed_in, hR_open.preimage continuous_subtype_val⟩
        have := h_clopen.connectedComponent_subset hp_in
        rintro x hx
        rw [connectedComponentIn_eq_image] at hx
        · obtain ⟨y, hy, rfl⟩ := hx
          exact this hy
        · exact hp
      exact hconn_sub hq
    · exact hR_conn.isPreconnected.subset_connectedComponentIn ⟨hp_box.1, ha_lt, hb_gt⟩ hR_sub
  rw [hcomp_eq, closure_prod_eq, closure_Ioo (by norm_num), closure_Ioo (by linarith)]
  exact ncard_extremePoints_Icc_prod (by norm_num) (by linarith)

private lemma extremePoints_not_between {K : Set (ℝ × ℝ)} {v₁ d : ℝ × ℝ} (hd : d ≠ 0)
    {a b c : ℝ} {va vb vc : ℝ × ℝ} (haE : va ∈ Set.extremePoints ℝ K) (hbK : vb ∈ K) (hcK : vc ∈ K)
    (hvb : vb = v₁ + b • d) (hvc : vc = v₁ + c • d) (hva : va = v₁ + a • d)
    (hba : b < a) (hac : a < c) : False := by
  have hcb : c - b ≠ 0 := by linarith
  have hopen : va ∈ openSegment ℝ vb vc := by
    refine ⟨(c - a) / (c - b), (a - b) / (c - b),
      div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith),
      by field_simp [hcb]; ring, ?_⟩
    rw [hvb, hvc, hva]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp [hcb]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp [hcb]; ring
  have heq : vb = va := haE.2 hbK hcK hopen
  rw [hvb, hva] at heq
  have hbd : b • d = a • d := add_left_cancel heq
  have hsub : (b - a) • d = 0 := by rw [sub_smul, hbd, sub_self]
  exact hd ((smul_eq_zero_iff_right (by linarith : b - a ≠ 0)).mp hsub)

private lemma card_extremePoints_ge_three {K P_open : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hpP : p ∈ P_open) (hPOpen : IsOpen P_open) (hPK : K = closure P_open)
    (hK_compact : IsCompact K) (hK_conv : Convex ℝ K)
    {E_fin : Finset (ℝ × ℝ)} (hE_fin_mem : ∀ v, v ∈ E_fin ↔ v ∈ Set.extremePoints ℝ K) :
    3 ≤ E_fin.card := by
  by_contra hlt3
  have hle2 : E_fin.card ≤ 2 := by omega
  have hKM := closure_convexHull_extremePoints hK_compact hK_conv
  have hline : ∃ (a b c : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧ ∀ v ∈ Set.extremePoints ℝ K, a * v.1 + b * v.2 = c := by
    rcases (by omega : E_fin.card = 0 ∨ E_fin.card = 1 ∨ E_fin.card = 2) with h0 | h1 | h2
    · have hE0 := Finset.card_eq_zero.mp h0
      refine ⟨1, 0, 0, Or.inl one_ne_zero, fun v hv => ?_⟩
      exfalso
      have : v ∈ (∅ : Finset (ℝ × ℝ)) := hE0 ▸ (hE_fin_mem v).mpr hv
      exact absurd this (Finset.notMem_empty v)
    · obtain ⟨v₁, hv₁⟩ := Finset.card_eq_one.mp h1
      refine ⟨1, 0, v₁.1, Or.inl one_ne_zero, fun v hv => ?_⟩
      have : v ∈ ({v₁} : Finset (ℝ × ℝ)) := hv₁ ▸ (hE_fin_mem v).mpr hv
      rw [Finset.mem_singleton] at this
      rw [this]; ring
    · obtain ⟨v₁, v₂, heq, hv₁₂⟩ := Finset.card_eq_two.mp h2
      refine ⟨-(v₂.2 - v₁.2), v₂.1 - v₁.1, -(v₂.2 - v₁.2) * v₁.1 + (v₂.1 - v₁.1) * v₁.2, ?_,
        fun v hv => ?_⟩
      · by_contra h0
        rw [not_or, not_not, not_not] at h0
        have h01 := h0.1
        have h02 := h0.2
        apply heq; ext <;> linarith only [h01, h02]
      · have : v ∈ ({v₁, v₂} : Finset (ℝ × ℝ)) := hv₁₂ ▸ (hE_fin_mem v).mpr hv
        rcases Finset.mem_insert.mp this with rfl | h2'
        · ring
        · rw [Finset.mem_singleton.mp h2']; ring
  obtain ⟨a, b, c, hab, hline_E⟩ := hline
  let H : Set (ℝ × ℝ) := {q | a * q.1 + b * q.2 = c}
  have hH_conv : Convex ℝ H := by
    intro x hx y hy r s _ _ hrs
    change a * (r * x.1 + s * y.1) + b * (r * x.2 + s * y.2) = c
    have hx' : a * x.1 + b * x.2 = c := hx
    have hy' : a * y.1 + b * y.2 = c := hy
    linear_combination r * hx' + s * hy' + c * hrs
  have hH_closed : IsClosed H :=
    isClosed_singleton.preimage
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
  have hK_sub_H : K ⊆ H := by
    rw [← hKM]
    exact hH_closed.closure_subset_iff.mpr (convexHull_min hline_E hH_conv)
  let dir : ℝ × ℝ := (a, b)
  have hcont_line : Continuous (fun t : ℝ => p + t • dir) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h_open_line : IsOpen ((fun t : ℝ => p + t • dir) ⁻¹' P_open) :=
    hPOpen.preimage hcont_line
  have h0_mem : (0 : ℝ) ∈ (fun t : ℝ => p + t • dir) ⁻¹' P_open := by
    simpa using hpP
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp h_open_line 0 h0_mem
  let δ := ε / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith only [hε_pos]
  let p' := p + δ • dir
  have hp'_P : p' ∈ P_open := hball (by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos, δ]; linarith only [hε_pos])
  have hp'_K : p' ∈ K := hPK ▸ subset_closure hp'_P
  have hp_H : a * p.1 + b * p.2 = c := hK_sub_H (hPK ▸ subset_closure hpP)
  have hp'_H : a * p'.1 + b * p'.2 = c := hK_sub_H hp'_K
  have hzero : δ * (a ^ 2 + b ^ 2) = 0 := by
    simp only [p', dir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp'_H
    linarith only [hp_H, hp'_H]
  rcases mul_eq_zero.mp hzero with h | h
  · exact hδ_pos.ne' h
  · have hsum0 : a ^ 2 = 0 ∧ b ^ 2 = 0 :=
      (add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg b)).mp h
    have ha0 : a = 0 := sq_eq_zero_iff.mp hsum0.1
    have hb0 : b = 0 := sq_eq_zero_iff.mp hsum0.2
    rcases hab with h1 | h2
    · exact h1 ha0
    · exact h2 hb0

private lemma faceRegion_pos_pos {m n : ℕ} (hm0 : m ≠ 0) (hn0 : n ≠ 0)
    (p : ℝ × ℝ) (hp : p ∈ faceRegion m n) :
    (Set.extremePoints ℝ (closure (connectedComponentIn (faceRegion m n) p))).ncard = 3 ∨
      (Set.extremePoints ℝ (closure (connectedComponentIn (faceRegion m n) p))).ncard = 4 := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  classical
  let U_box : Finset ℤ := Finset.Icc (-(m : ℤ)) m
  let V_box : Finset ℤ := Finset.Icc (-(n : ℤ)) n
  let W_box : Finset ℤ := Finset.Icc (-(m + n : ℤ)) (m + n : ℤ)
  let allTriples : Finset (ℤ × ℤ × ℤ) :=
    (U_box.product (V_box.product W_box)).filter fun t =>
      (t.1 ≠ 0 ∨ t.2.1 ≠ 0) ∧
      IsFareyLine m n {q | evalT t q = 0} ∧
      0 < evalT t p
  have hall_farey : ∀ L : Set (ℝ × ℝ), IsFareyLine m n L → p ∉ L →
      ∃ t ∈ allTriples, L = {q | evalT t q = 0} := by
    rintro L ⟨u, v, w, huv, hu, hv, rfl, hbd⟩ hpL
    have hbd_ne : ({q : ℝ × ℝ | (u : ℝ) * q.1 + (v : ℝ) * q.2 + (w : ℝ) = 0} ∩ border).Nonempty := by
      rw [← Set.encard_pos]
      calc (0 : ℕ∞) < 2 := by norm_num
        _ ≤ _ := hbd
    obtain ⟨q₀, hq₀L, hq₀b⟩ := hbd_ne
    have hq₀_box := (border_mem_iff q₀).mp hq₀b |>.1
    have hw_bnd : |w| ≤ (m + n : ℤ) := by
      have hq0_eq : (u : ℝ) * q₀.1 + (v : ℝ) * q₀.2 + (w : ℝ) = 0 := hq₀L
      have h1 : |(w : ℝ)| ≤ (m : ℝ) + (n : ℝ) := by
        have : (w : ℝ) = -((u : ℝ) * q₀.1 + (v : ℝ) * q₀.2) := by linarith
        rw [this, abs_neg]
        have hx : |q₀.1| ≤ 1 := abs_le.mpr ⟨by linarith [hq₀_box.1.1], by linarith [hq₀_box.1.2]⟩
        have hy : |q₀.2| ≤ 1 := abs_le.mpr ⟨by linarith [hq₀_box.2.1], by linarith [hq₀_box.2.2]⟩
        calc |(u : ℝ) * q₀.1 + (v : ℝ) * q₀.2|
            ≤ |(u : ℝ) * q₀.1| + |(v : ℝ) * q₀.2| := abs_add_le _ _
          _ = |(u : ℝ)| * |q₀.1| + |(v : ℝ)| * |q₀.2| := by rw [abs_mul, abs_mul]
          _ ≤ (m : ℝ) * 1 + (n : ℝ) * 1 := by
              gcongr <;> exact_mod_cast (by assumption : _ ≤ _)
          _ = (m : ℝ) + (n : ℝ) := by ring
      exact_mod_cast h1
    have hu' := abs_le.mp hu
    have hv' := abs_le.mp hv
    have hw' := abs_le.mp hw_bnd
    have hne0 : (u : ℝ) * p.1 + (v : ℝ) * p.2 + (w : ℝ) ≠ 0 := hpL
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · refine ⟨(-u, -v, -w), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
          Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩⟩,
          (by rcases huv with h | h <;> [left; right] <;> dsimp <;> omega), ?_, ?_⟩
        · refine ⟨-u, -v, -w, (by rcases huv with h | h <;> [left; right] <;> omega),
            by simpa [abs_neg] using hu, by simpa [abs_neg] using hv, ?_, ?_⟩
          · ext q; simp only [Set.mem_setOf_eq, evalT, Int.cast_neg]
          · convert hbd using 3
            ext q; simp only [Set.mem_setOf_eq, evalT, Int.cast_neg]; constructor <;> intro h <;> linarith
        · simp only [evalT, Int.cast_neg]; linarith
      · ext q; simp only [Set.mem_setOf_eq, evalT, Int.cast_neg]; constructor <;> intro h <;> linarith
    · refine ⟨(u, v, w), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
        Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩⟩,
        huv, ⟨u, v, w, huv, hu, hv, rfl, hbd⟩, hpos⟩
  -- The 4 boundary lines are in allTriples
  have hp_box := hp.1
  have hbx0 : (1, 0, 0) ∈ allTriples := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
      Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩⟩, Or.inl (by norm_num), ?_, ?_⟩
    · refine ⟨1, 0, 0, Or.inl (by norm_num), by norm_num; exact_mod_cast hm1, by norm_num, rfl, ?_⟩
      have hsub : ({(0, 0), (0, 1)} : Set (ℝ × ℝ)) ⊆
          {q : ℝ × ℝ | evalT (1, 0, 0) q = 0} ∩ border := by
        intro q hq
        rcases hq with rfl | rfl <;> simp [evalT, border_mem_iff]
      calc (2 : ℕ∞) = ({(0, 0), (0, 1)} : Set (ℝ × ℝ)).encard := by
            rw [Set.encard_pair (by norm_num)]
        _ ≤ _ := Set.encard_le_encard hsub
    · simpa [evalT] using hp_box.1.1
  have hbx1 : (-1, 0, 1) ∈ allTriples := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
      Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩⟩, Or.inl (by norm_num), ?_, ?_⟩
    · refine ⟨-1, 0, 1, Or.inl (by norm_num), by norm_num; exact_mod_cast hm1, by norm_num, rfl, ?_⟩
      have hsub : ({(1, 0), (1, 1)} : Set (ℝ × ℝ)) ⊆
          {q : ℝ × ℝ | evalT (-1, 0, 1) q = 0} ∩ border := by
        intro q hq
        rcases hq with rfl | rfl <;> simp [evalT, border_mem_iff]
      calc (2 : ℕ∞) = ({(1, 0), (1, 1)} : Set (ℝ × ℝ)).encard := by
            rw [Set.encard_pair (by norm_num)]
        _ ≤ _ := Set.encard_le_encard hsub
    · simp only [evalT]; norm_num; linarith [hp_box.1.2]
  have hby0 : (0, 1, 0) ∈ allTriples := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
      Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩⟩, Or.inr (by norm_num), ?_, ?_⟩
    · refine ⟨0, 1, 0, Or.inr (by norm_num), by norm_num, by norm_num; exact_mod_cast hn1, rfl, ?_⟩
      have hsub : ({(0, 0), (1, 0)} : Set (ℝ × ℝ)) ⊆
          {q : ℝ × ℝ | evalT (0, 1, 0) q = 0} ∩ border := by
        intro q hq
        rcases hq with rfl | rfl <;> simp [evalT, border_mem_iff]
      calc (2 : ℕ∞) = ({(0, 0), (1, 0)} : Set (ℝ × ℝ)).encard := by
            rw [Set.encard_pair (by norm_num)]
        _ ≤ _ := Set.encard_le_encard hsub
    · simpa [evalT] using hp_box.2.1
  have hby1 : (0, -1, 1) ∈ allTriples := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
      Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩⟩, Or.inr (by norm_num), ?_, ?_⟩
    · refine ⟨0, -1, 1, Or.inr (by norm_num), by norm_num, by norm_num; exact_mod_cast hn1, rfl, ?_⟩
      have hsub : ({(0, 1), (1, 1)} : Set (ℝ × ℝ)) ⊆
          {q : ℝ × ℝ | evalT (0, -1, 1) q = 0} ∩ border := by
        intro q hq
        rcases hq with rfl | rfl <;> simp [evalT, border_mem_iff]
      calc (2 : ℕ∞) = ({(0, 1), (1, 1)} : Set (ℝ × ℝ)).encard := by
            rw [Set.encard_pair (by norm_num)]
        _ ≤ _ := Set.encard_le_encard hsub
    · simp only [evalT]; norm_num; linarith [hp_box.2.2]
  let P_open : Set (ℝ × ℝ) := {q | ∀ t ∈ allTriples, 0 < evalT t q}
  have hevalT_cont : ∀ t, Continuous (evalT t) := fun t =>
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add continuous_const
  have hP_open : IsOpen P_open := by
    have : P_open = ⋂ t ∈ allTriples, {q | 0 < evalT t q} := by ext q; simp [P_open]
    rw [this]
    exact allTriples.finite_toSet.isOpen_biInter fun t _ => (hevalT_cont t).isOpen_preimage _ isOpen_Ioi
  have hP_conv : Convex ℝ P_open := by
    intro x hx y hy a b ha hb hab t ht
    have hlin : evalT t (a • x + b • y) = a * evalT t x + b * evalT t y := by
      calc evalT t (a • x + b • y)
          = (t.1 : ℝ) * (a * x.1 + b * y.1) + (t.2.1 : ℝ) * (a * x.2 + b * y.2) +
              (a + b) * (t.2.2 : ℝ) := by
            simp only [evalT, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
              smul_eq_mul, hab, one_mul]
        _ = a * evalT t x + b * evalT t y := by simp only [evalT]; ring
    rw [hlin]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simp [hy t ht]
    · have ha1 : 0 < a * evalT t x := mul_pos ha_pos (hx t ht)
      have hb1 : 0 ≤ b * evalT t y := mul_nonneg hb (hy t ht).le
      linarith
  have hp_in_P : p ∈ P_open := fun t ht => (Finset.mem_filter.mp ht).2.2.2
  have hP_sub_face : P_open ⊆ faceRegion m n := by
    intro q hq
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · simpa [evalT] using hq _ hbx0
    · have := hq _ hbx1; simp only [evalT] at this; norm_num at this; linarith
    · simpa [evalT] using hq _ hby0
    · have := hq _ hby1; simp only [evalT] at this; norm_num at this; linarith
    · rw [Set.mem_iUnion₂]
      rintro ⟨L, hL, hqL⟩
      have hpL : p ∉ L := fun hp_mem => hp.2 (Set.mem_iUnion₂.mpr ⟨L, hL, hp_mem⟩)
      obtain ⟨t, ht, rfl⟩ := hall_farey L hL hpL
      exact (hq t ht).ne' hqL
  have hcomp_eq : connectedComponentIn (faceRegion m n) p = P_open := by
    apply le_antisymm
    · have h_closed_in : IsClosed {q : faceRegion m n | q.1 ∈ P_open} := by
        rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
        rintro ⟨q, hq⟩ hq_not
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, P_open, not_forall, not_lt] at hq_not
        obtain ⟨t, ht, hle⟩ := hq_not
        have ht_farey : IsFareyLine m n {x | evalT t x = 0} := (Finset.mem_filter.mp ht).2.2.1
        have hne0 : evalT t q ≠ 0 := fun h0 =>
          hq.2 (Set.mem_iUnion₂.mpr ⟨_, ht_farey, h0⟩)
        have hlt : evalT t q < 0 := lt_of_le_of_ne hle hne0
        refine ⟨{x : faceRegion m n | evalT t x.1 < 0}, fun x hx => ?_,
          ((hevalT_cont t).comp continuous_subtype_val).isOpen_preimage _ isOpen_Iio, hlt⟩
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, P_open, not_forall, not_lt]
        exact ⟨t, ht, hx.le⟩
      have h_clopen : IsClopen {q : faceRegion m n | q.1 ∈ P_open} :=
        ⟨h_closed_in, hP_open.preimage continuous_subtype_val⟩
      have hsub := h_clopen.connectedComponent_subset (x := ⟨p, hp⟩) hp_in_P
      intro q hq
      rw [connectedComponentIn_eq_image] at hq
      · obtain ⟨y, hy, rfl⟩ := hq
        exact hsub hy
      · exact hp
    · exact hP_conv.isPreconnected.subset_connectedComponentIn hp_in_P hP_sub_face
  let K : Set (ℝ × ℝ) := closure P_open
  have hK_eq : K = {q | ∀ t ∈ allTriples, 0 ≤ evalT t q} := by
    ext q
    constructor
    · intro hq t ht
      have hsub : P_open ⊆ {x | 0 ≤ evalT t x} := fun x hx => (hx t ht).le
      have hcl : IsClosed {x | 0 ≤ evalT t x} := isClosed_Ici.preimage (hevalT_cont t)
      exact hcl.closure_subset_iff.mpr hsub hq
    · intro hq
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hpq : p ≠ q ∨ p = q := ne_or_eq p q
      rcases hpq with hne | rfl
      · let d := dist p q
        have hd_pos : 0 < d := dist_pos.mpr hne
        let δ := min (1 / 2) (ε / (2 * d))
        have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
        have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        let q' := (1 - δ) • q + δ • p
        refine ⟨q', fun t ht => ?_, ?_⟩
        · have hlin : evalT t q' = (1 - δ) * evalT t q + δ * evalT t p := by
            simp only [q', evalT, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
            ring
          rw [hlin]
          have h1 : 0 ≤ (1 - δ) * evalT t q := mul_nonneg (by linarith) (hq t ht)
          have h2 : 0 < δ * evalT t p := mul_pos hδ_pos (hp_in_P t ht)
          linarith
        · have hdiff : q - q' = δ • (q - p) := by
            simp only [q']; ext <;> simp <;> ring
          rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hδ_pos.le]
          have hnorm : ‖q - p‖ = d := by rw [← dist_eq_norm, dist_comm]
          rw [hnorm]
          have : δ ≤ ε / (2 * d) := min_le_right _ _
          calc δ * d ≤ (ε / (2 * d)) * d := mul_le_mul_of_nonneg_right this hd_pos.le
            _ = ε / 2 := by field_simp [hd_pos.ne']
            _ < ε := by linarith
      · exact ⟨p, hp_in_P, by simp [hε]⟩
  have hK_box : K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro q hq
    rw [hK_eq] at hq
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simpa [evalT] using hq _ hbx0
    · have := hq _ hbx1; simp only [evalT] at this; norm_num at this; linarith
    · simpa [evalT] using hq _ hby0
    · have := hq _ hby1; simp only [evalT] at this; norm_num at this; linarith
  have hK_closed : IsClosed K := isClosed_closure
  have hK_compact : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_box
  have hK_conv : Convex ℝ K := hP_conv.closure
  -- Minimal defining Finset S_ess ⊆ allTriples
  have hS_ess_ex : ∃ S : Finset (ℤ × ℤ × ℤ), S ⊆ allTriples ∧
      {q | ∀ t ∈ S, 0 ≤ evalT t q} = K ∧
      ∀ S' ⊂ S, {q | ∀ t ∈ S', 0 ≤ evalT t q} ≠ K := by
    let P : Finset (ℤ × ℤ × ℤ) → Prop :=
      fun S => S ⊆ allTriples ∧ {q | ∀ t ∈ S, 0 ≤ evalT t q} = K
    have hex : ∃ S, P S := ⟨allTriples, Finset.Subset.rfl, hK_eq.symm⟩
    obtain ⟨S, hPS, hmin⟩ := Finset.exists_min_image
      (allTriples.powerset.filter P) Finset.card
      ⟨allTriples, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
        ⟨Finset.Subset.rfl, hK_eq.symm⟩⟩⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hPS
    refine ⟨S, hPS.1, hPS.2.2, fun S' hS' heq => ?_⟩
    have hS'_mem : S' ∈ allTriples.powerset.filter P :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans hS'.subset hPS.1),
        ⟨Finset.Subset.trans hS'.subset hPS.1, heq⟩⟩
    have hcard_lt : S'.card < S.card := Finset.card_lt_card hS'
    have hcard_le := hmin S' hS'_mem
    omega
  obtain ⟨S_ess, hS_sub, hS_eq, hS_min⟩ := hS_ess_ex
  have hz_ex : ∀ t ∈ S_ess, ∃ z ∈ K, evalT t z = 0 ∧ ∀ t' ∈ S_ess, t' ≠ t → 0 < evalT t' z := by
    intro t ht
    have hne : {q | ∀ t' ∈ S_ess.erase t, 0 ≤ evalT t' q} ≠ K :=
      hS_min (S_ess.erase t) (Finset.erase_ssubset ht)
    have hsup : K ⊆ {q | ∀ t' ∈ S_ess.erase t, 0 ≤ evalT t' q} := by
      rw [← hS_eq]
      intro q hq t' ht'
      exact hq t' (Finset.mem_of_mem_erase ht')
    have hss : K ⊂ {q | ∀ t' ∈ S_ess.erase t, 0 ≤ evalT t' q} :=
      Set.ssubset_iff_subset_ne.mpr ⟨hsup, hne.symm⟩
    obtain ⟨q, hq_mem, hq_not⟩ := Set.exists_of_ssubset hss
    have hqt_neg : evalT t q < 0 := by
      by_contra hge
      push Not at hge
      apply hq_not
      rw [← hS_eq]
      intro t' ht'
      by_cases heq : t' = t
      · rwa [heq]
      · exact hq_mem t' (Finset.mem_erase.mpr ⟨heq, ht'⟩)
    have htp : 0 < evalT t p := hp_in_P t (hS_sub ht)
    let lam₀ := evalT t p / (evalT t p - evalT t q)
    have hlam_pos : 0 < lam₀ := div_pos htp (by linarith)
    have hlam_lt1 : lam₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let z := (1 - lam₀) • p + lam₀ • q
    refine ⟨z, ?_, ?_, ?_⟩
    · rw [← hS_eq]
      intro t' ht'
      have hlin : evalT t' z = (1 - lam₀) * evalT t' p + lam₀ * evalT t' q := by
        simp only [z, evalT, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        ring
      rw [hlin]
      by_cases heq : t' = t
      · subst heq
        have hdenom : evalT t' p - evalT t' q ≠ 0 := by linarith
        have hzero : (1 - lam₀) * evalT t' p + lam₀ * evalT t' q = 0 := by
          dsimp [lam₀]
          field_simp [hdenom]
          ring
        linarith
      · have h1 := (hp_in_P t' (hS_sub ht')).le
        have h2 := hq_mem t' (Finset.mem_erase.mpr ⟨heq, ht'⟩)
        nlinarith
    · have hlin : evalT t z = (1 - lam₀) * evalT t p + lam₀ * evalT t q := by
        simp only [z, evalT, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        ring
      rw [hlin]
      have hdenom : evalT t p - evalT t q ≠ 0 := by linarith
      dsimp [lam₀]
      field_simp [hdenom]
      ring
    · intro t' ht' hne_t
      have hlin : evalT t' z = (1 - lam₀) * evalT t' p + lam₀ * evalT t' q := by
        simp only [z, evalT, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        ring
      rw [hlin]
      have h1 : 0 < (1 - lam₀) * evalT t' p := mul_pos (by linarith) (hp_in_P t' (hS_sub ht'))
      have h2 : 0 ≤ lam₀ * evalT t' q := mul_nonneg hlam_pos.le (hq_mem t' (Finset.mem_erase.mpr ⟨hne_t, ht'⟩))
      linarith
  -- Step A: S_ess.card ≤ 4 (4-quadrant pigeonhole)
  have hS_le4 : S_ess.card ≤ 4 := by
    by_contra hgt4
    have hge5 : 4 < S_ess.card := by omega
    let quad : ℤ × ℤ × ℤ → Bool × Bool := fun t => (decide (0 ≤ t.1), decide (0 ≤ t.2.1))
    have hquad_card : (Finset.univ : Finset (Bool × Bool)).card < S_ess.card := by
      simpa using hge5
    obtain ⟨t₁, ht₁, t₂, ht₂, hne12, hq_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hquad_card (fun t _ => Finset.mem_univ (quad t))
    have hq1 : (0 ≤ t₁.1 ↔ 0 ≤ t₂.1) := by
      have := congr_arg Prod.fst hq_eq
      simpa [quad] using this
    have hq2 : (0 ≤ t₁.2.1 ↔ 0 ≤ t₂.2.1) := by
      have := congr_arg Prod.snd hq_eq
      simpa [quad] using this
    have ht₁_mem := (Finset.mem_filter.mp (hS_sub ht₁)).1
    have ht₂_mem := (Finset.mem_filter.mp (hS_sub ht₂)).1
    have ht₁_1 : -(m : ℤ) ≤ t₁.1 ∧ t₁.1 ≤ m :=
      Finset.mem_Icc.mp (Finset.mem_product.mp (show (t₁.1, t₁.2) ∈ _ from ht₁_mem)).1
    have ht₁_2 : -(n : ℤ) ≤ t₁.2.1 ∧ t₁.2.1 ≤ n :=
      Finset.mem_Icc.mp (Finset.mem_product.mp (show (t₁.2.1, t₁.2.2) ∈ _ from
        (Finset.mem_product.mp (show (t₁.1, t₁.2) ∈ _ from ht₁_mem)).2)).1
    have ht₂_1 : -(m : ℤ) ≤ t₂.1 ∧ t₂.1 ≤ m :=
      Finset.mem_Icc.mp (Finset.mem_product.mp (show (t₂.1, t₂.2) ∈ _ from ht₂_mem)).1
    have ht₂_2 : -(n : ℤ) ≤ t₂.2.1 ∧ t₂.2.1 ≤ n :=
      Finset.mem_Icc.mp (Finset.mem_product.mp (show (t₂.2.1, t₂.2.2) ∈ _ from
        (Finset.mem_product.mp (show (t₂.1, t₂.2) ∈ _ from ht₂_mem)).2)).1
    have hu_bnd : |t₁.1 - t₂.1| ≤ (m : ℤ) := by
      rw [abs_le]
      by_cases h1 : 0 ≤ t₁.1
      · have h2 := hq1.mp h1; constructor <;> omega
      · have h2 : ¬(0 ≤ t₂.1) := fun h => h1 (hq1.mpr h); constructor <;> omega
    have hv_bnd : |t₁.2.1 - t₂.2.1| ≤ (n : ℤ) := by
      rw [abs_le]
      by_cases h1 : 0 ≤ t₁.2.1
      · have h2 := hq2.mp h1; constructor <;> omega
      · have h2 : ¬(0 ≤ t₂.2.1) := fun h => h1 (hq2.mpr h); constructor <;> omega
    obtain ⟨z₁, hz₁K, hz₁_0, hz₁_pos⟩ := hz_ex t₁ ht₁
    obtain ⟨z₂, hz₂K, hz₂_0, hz₂_pos⟩ := hz_ex t₂ ht₂
    have huv_ne : t₁.1 - t₂.1 ≠ 0 ∨ t₁.2.1 - t₂.2.1 ≠ 0 := by
      by_contra h0
      rw [not_or, not_not, not_not] at h0
      have h_eq1 : t₁.1 = t₂.1 := sub_eq_zero.mp h0.1
      have h_eq2 : t₁.2.1 = t₂.2.1 := sub_eq_zero.mp h0.2
      have hdiff1 : evalT t₁ z₁ - evalT t₂ z₁ = (t₁.2.2 : ℝ) - (t₂.2.2 : ℝ) := by
        simp only [evalT, h_eq1, h_eq2]; ring
      have hdiff2 : evalT t₁ z₂ - evalT t₂ z₂ = (t₁.2.2 : ℝ) - (t₂.2.2 : ℝ) := by
        simp only [evalT, h_eq1, h_eq2]; ring
      have hlt1 : evalT t₁ z₁ - evalT t₂ z₁ < 0 := by linarith [hz₁_0, hz₁_pos t₂ ht₂ hne12.symm]
      have hgt2 : 0 < evalT t₁ z₂ - evalT t₂ z₂ := by linarith [hz₂_0, hz₂_pos t₁ ht₁ hne12]
      linarith
    have hdiff_z₁ : evalT t₁ z₁ - evalT t₂ z₁ < 0 := by linarith [hz₁_0, hz₁_pos t₂ ht₂ hne12.symm]
    have hdiff_z₂ : 0 < evalT t₁ z₂ - evalT t₂ z₂ := by linarith [hz₂_0, hz₂_pos t₁ ht₁ hne12]
    -- Nudge z₁, z₂ slightly toward p so both lie in P_open
    have hex_qstar : ∃ qstar ∈ P_open, evalT (t₁.1 - t₂.1, t₁.2.1 - t₂.2.1, t₁.2.2 - t₂.2.2) qstar = 0 := by
      let f_diff : ℝ × ℝ → ℝ := fun q => evalT t₁ q - evalT t₂ q
      have hf_diff_eq : ∀ q, f_diff q = evalT (t₁.1 - t₂.1, t₁.2.1 - t₂.2.1, t₁.2.2 - t₂.2.2) q := by
        intro q; simp only [f_diff, evalT, Int.cast_sub]; ring
      let d₁ := -(f_diff z₁)
      let d₂ := f_diff z₂
      have hd₁ : 0 < d₁ := by dsimp [d₁, f_diff]; linarith
      have hd₂ : 0 < d₂ := by dsimp [d₂, f_diff]; linarith
      let M := |f_diff p| + 1
      let δ := min (1 / 2) (min d₁ d₂ / (2 * (M + d₁ + d₂)))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let z₁' := (1 - δ) • z₁ + δ • p
      let z₂' := (1 - δ) • z₂ + δ • p
      have hz₁'_in : z₁' ∈ P_open := by
        intro t ht
        have hlin : evalT t z₁' = (1 - δ) * evalT t z₁ + δ * evalT t p := by
          simp only [z₁', evalT, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          ring
        rw [hlin]
        have hq : 0 ≤ evalT t z₁ := (hK_eq ▸ hz₁K) t ht
        have hp' : 0 < evalT t p := hp_in_P t ht
        nlinarith
      have hz₂'_in : z₂' ∈ P_open := by
        intro t ht
        have hlin : evalT t z₂' = (1 - δ) * evalT t z₂ + δ * evalT t p := by
          simp only [z₂', evalT, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          ring
        rw [hlin]
        have hq : 0 ≤ evalT t z₂ := (hK_eq ▸ hz₂K) t ht
        have hp' : 0 < evalT t p := hp_in_P t ht
        nlinarith
      have hf1 : f_diff z₁' < 0 := by
        have hlin : f_diff z₁' = (1 - δ) * f_diff z₁ + δ * f_diff p := by
          simp only [f_diff, z₁', evalT, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          ring
        rw [hlin]
        have hδ_le : δ ≤ d₁ / (2 * (M + d₁ + d₂)) :=
          le_trans (min_le_right _ _) (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
        have hfp : f_diff p ≤ M := by linarith [le_abs_self (f_diff p)]
        have : δ * (f_diff p + d₁) ≤ d₁ / 2 := by
          calc δ * (f_diff p + d₁) ≤ δ * (M + d₁ + d₂) := by
                apply mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
            _ ≤ (d₁ / (2 * (M + d₁ + d₂))) * (M + d₁ + d₂) :=
                mul_le_mul_of_nonneg_right hδ_le (by positivity)
            _ = d₁ / 2 := by field_simp [show M + d₁ + d₂ ≠ 0 by positivity]
        nlinarith
      have hf2 : 0 < f_diff z₂' := by
        have hlin : f_diff z₂' = (1 - δ) * f_diff z₂ + δ * f_diff p := by
          simp only [f_diff, z₂', evalT, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          ring
        rw [hlin]
        have hδ_le : δ ≤ d₂ / (2 * (M + d₁ + d₂)) :=
          le_trans (min_le_right _ _) (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))
        have hfp : -M ≤ f_diff p := by linarith [neg_le_abs (f_diff p)]
        have : δ * (d₂ - f_diff p) ≤ d₂ / 2 := by
          calc δ * (d₂ - f_diff p) ≤ δ * (M + d₁ + d₂) := by
                apply mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
            _ ≤ (d₂ / (2 * (M + d₁ + d₂))) * (M + d₁ + d₂) :=
                mul_le_mul_of_nonneg_right hδ_le (by positivity)
            _ = d₂ / 2 := by field_simp [show M + d₁ + d₂ ≠ 0 by positivity]
        nlinarith
      let s₀ := (-f_diff z₁') / (f_diff z₂' - f_diff z₁')
      have hs0_pos : 0 < s₀ := div_pos (by linarith) (by linarith)
      have hs0_lt1 : s₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      let qstar := (1 - s₀) • z₁' + s₀ • z₂'
      refine ⟨qstar, hP_conv hz₁'_in hz₂'_in (by linarith) hs0_pos.le (by ring), ?_⟩
      rw [← hf_diff_eq]
      have hlin : f_diff qstar = (1 - s₀) * f_diff z₁' + s₀ * f_diff z₂' := by
        simp only [f_diff, qstar, evalT, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        ring
      rw [hlin]
      simp only [s₀]
      field_simp [show f_diff z₂' - f_diff z₁' ≠ 0 by linarith]
      ring
    obtain ⟨qstar, hqstar_P, hqstar_0⟩ := hex_qstar
    have hqstar_box : qstar ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := (hP_sub_face hqstar_P).1
    have hLstar_farey := @farey_of_mem_Ioo m n (t₁.1 - t₂.1) (t₁.2.1 - t₂.2.1) (t₁.2.2 - t₂.2.2)
      huv_ne hu_bnd hv_bnd ⟨qstar, hqstar_box, by simpa [evalT, Int.cast_sub] using hqstar_0⟩
    have hqstar_face : qstar ∈ faceRegion m n := hP_sub_face hqstar_P
    exact hqstar_face.2 (Set.mem_iUnion₂.mpr ⟨_, hLstar_farey, by simpa [evalT, Int.cast_sub] using hqstar_0⟩)
  -- Step B: Bound extreme points E := Set.extremePoints ℝ K
  let E := Set.extremePoints ℝ K
  have hE_sub : E ⊆ K := fun _ hx => hx.1
  -- Every v ∈ E lies on ≥ 2 distinct lines of S_ess
  have hE_ge2 : ∀ v ∈ E, 2 ≤ (S_ess.filter (fun t => evalT t v = 0)).card := by
    intro v hv
    by_contra hlt2
    have hle1 : (S_ess.filter (fun t => evalT t v = 0)).card ≤ 1 := by omega
    have h_ex_dir : ∃ d : ℝ × ℝ, d ≠ 0 ∧ ∀ t ∈ S_ess, evalT t v = 0 →
        (t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2 = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · refine ⟨(1, 0), by norm_num, fun t ht h0v => ?_⟩
        exfalso
        have hmem : t ∈ S_ess.filter (fun t => evalT t v = 0) := Finset.mem_filter.mpr ⟨ht, h0v⟩
        rw [Finset.card_eq_zero.mp h0] at hmem
        exact absurd hmem (Finset.notMem_empty t)
      · obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp h1
        have ht₀_mem : t₀ ∈ S_ess.filter (fun t => evalT t v = 0) := ht₀ ▸ Finset.mem_singleton_self t₀
        have ht₀_S : t₀ ∈ S_ess := (Finset.mem_filter.mp ht₀_mem).1
        have ht₀_ne : t₀.1 ≠ 0 ∨ t₀.2.1 ≠ 0 := (Finset.mem_filter.mp (hS_sub ht₀_S)).2.1
        refine ⟨(-(t₀.2.1 : ℝ), (t₀.1 : ℝ)), ?_, fun t ht htv => ?_⟩
        · intro h0
          have h1' := congr_arg Prod.fst h0
          have h2' := congr_arg Prod.snd h0
          simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero, Int.cast_eq_zero] at h1' h2'
          omega
        · have hmem : t ∈ S_ess.filter (fun t => evalT t v = 0) := Finset.mem_filter.mpr ⟨ht, htv⟩
          rw [ht₀, Finset.mem_singleton] at hmem
          subst hmem
          ring
    obtain ⟨d, hd_ne, hd_orth⟩ := h_ex_dir
    let S_pos := S_ess.filter (fun t => evalT t v ≠ 0)
    have hvK : v ∈ K := hE_sub hv
    have hv_pos : ∀ t ∈ S_pos, 0 < evalT t v := by
      intro t ht
      have h1 := (Finset.mem_filter.mp ht).1
      have h2 := (Finset.mem_filter.mp ht).2
      exact lt_of_le_of_ne ((hS_eq ▸ hvK) t h1) h2.symm
    have hex_ε : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ S_pos, ε * |(t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2| ≤ evalT t v := by
      by_cases hne : S_pos.Nonempty
      · let f_ratio : (ℤ × ℤ × ℤ) → ℝ := fun t =>
          evalT t v / (|(t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2| + 1)
        obtain ⟨tₘ, htₘ, htₘ_min⟩ := S_pos.exists_min_image f_ratio hne
        refine ⟨f_ratio tₘ, div_pos (hv_pos tₘ htₘ) (by positivity), fun t ht => ?_⟩
        have hle := htₘ_min t ht
        have hden : 0 < |(t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2| + 1 := by positivity
        calc f_ratio tₘ * |(t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2|
            ≤ f_ratio t * |(t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2| :=
              mul_le_mul_of_nonneg_right hle (abs_nonneg _)
          _ ≤ f_ratio t * (|(t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2| + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (hv_pos t ht).le hden.le)
          _ = evalT t v := by
              dsimp [f_ratio]; field_simp [hden.ne']
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, zero_lt_one, fun t ht => by rw [hne] at ht; exact absurd ht (Finset.notMem_empty t)⟩
    obtain ⟨ε, hε_pos, hε⟩ := hex_ε
    have hv1 : v + ε • d ∈ K := by
      rw [← hS_eq]
      intro t ht
      have hlin : evalT t (v + ε • d) = evalT t v + ε * ((t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2) := by
        simp only [evalT, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hlin]
      by_cases h0 : evalT t v = 0
      · rw [h0, hd_orth t ht h0]; norm_num
      · have := hε t (Finset.mem_filter.mpr ⟨ht, h0⟩)
        linarith [neg_le_abs ((t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2),
          mul_le_mul_of_nonneg_left (neg_le_abs ((t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2)) hε_pos.le]
    have hv2 : v - ε • d ∈ K := by
      rw [← hS_eq]
      intro t ht
      have hlin : evalT t (v - ε • d) = evalT t v - ε * ((t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2) := by
        simp only [evalT, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hlin]
      by_cases h0 : evalT t v = 0
      · rw [h0, hd_orth t ht h0]; norm_num
      · have := hε t (Finset.mem_filter.mpr ⟨ht, h0⟩)
        linarith [le_abs_self ((t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2),
          mul_le_mul_of_nonneg_left (le_abs_self ((t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2)) hε_pos.le]
    have hmid : v ∈ openSegment ℝ (v + ε • d) (v - ε • d) := by
      refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
      ext <;> simp <;> ring
    have heq : v + ε • d = v := hv.2 hv1 hv2 hmid
    have hsub0 : ε • d = 0 := add_eq_left.mp heq
    rcases smul_eq_zero.mp hsub0 with hε0 | hd0
    · exact hε_pos.ne' hε0
    · exact hd_ne hd0
  -- Every v ∈ E is an intersection of 2 non-parallel lines in S_ess, so E is finite!
  have hE_fin : E.Finite := by
    let pairs : Finset ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
      (S_ess.product S_ess).filter fun tt => tt.1.1 * tt.2.2.1 - tt.1.2.1 * tt.2.1 ≠ 0
    have h_unique : ∀ t₁ t₂ : ℤ × ℤ × ℤ, t₁.1 * t₂.2.1 - t₁.2.1 * t₂.1 ≠ 0 →
        ∃ q₀ : ℝ × ℝ, ∀ q : ℝ × ℝ, evalT t₁ q = 0 ∧ evalT t₂ q = 0 → q = q₀ := by
      intro t₁ t₂ hdet
      let detR : ℝ := (t₁.1 : ℝ) * (t₂.2.1 : ℝ) - (t₁.2.1 : ℝ) * (t₂.1 : ℝ)
      have hdetR : detR ≠ 0 := by dsimp [detR]; exact_mod_cast hdet
      let q₀ : ℝ × ℝ :=
        (((t₁.2.1 : ℝ) * (t₂.2.2 : ℝ) - (t₁.2.2 : ℝ) * (t₂.2.1 : ℝ)) / detR,
         ((t₁.2.2 : ℝ) * (t₂.1 : ℝ) - (t₁.1 : ℝ) * (t₂.2.2 : ℝ)) / detR)
      refine ⟨q₀, fun q ⟨h1, h2⟩ => ?_⟩
      simp only [evalT] at h1 h2
      ext
      · dsimp [q₀]; field_simp [hdetR]
        linear_combination (t₂.2.1 : ℝ) * h1 - (t₁.2.1 : ℝ) * h2
      · dsimp [q₀]; field_simp [hdetR]
        linear_combination (t₁.1 : ℝ) * h2 - (t₂.1 : ℝ) * h1
    choose pt_of hpt_of using fun tt (h : tt ∈ pairs) =>
      h_unique tt.1 tt.2 (Finset.mem_filter.mp h).2
    let cand : Finset (ℝ × ℝ) := pairs.attach.image fun tt => pt_of tt.1 tt.2
    refine (cand.finite_toSet).subset fun v hv => ?_
    have hcard := hE_ge2 v hv
    obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (S_ess.filter (fun t => evalT t v = 0)).card)
    have ht₁S := (Finset.mem_filter.mp ht₁).1
    have ht₂S := (Finset.mem_filter.mp ht₂).1
    have hv1 : evalT t₁ v = 0 := (Finset.mem_filter.mp ht₁).2
    have hv2 : evalT t₂ v = 0 := (Finset.mem_filter.mp ht₂).2
    have hdet : t₁.1 * t₂.2.1 - t₁.2.1 * t₂.1 ≠ 0 := by
      intro hdet0
      -- If det = 0, then (u₁, v₁) and (u₂, v₂) are linearly dependent and share v, so parallel/proportional
      have ht₁_ne : t₁.1 ≠ 0 ∨ t₁.2.1 ≠ 0 := (Finset.mem_filter.mp (hS_sub ht₁S)).2.1
      have ht₂_ne : t₂.1 ≠ 0 ∨ t₂.2.1 ≠ 0 := (Finset.mem_filter.mp (hS_sub ht₂S)).2.1
      obtain ⟨z₁, _, hz₁0, hz₁pos⟩ := hz_ex t₁ ht₁S
      obtain ⟨z₂, _, hz₂0, hz₂pos⟩ := hz_ex t₂ ht₂S
      -- (t₂.1, t₂.2.1) = c * (t₁.1, t₁.2.1); since evalT t₁ v = evalT t₂ v = 0, f₂ = c * f₁
      have hlin_rel : ∀ q : ℝ × ℝ, (t₁.1 : ℝ) * evalT t₂ q = (t₂.1 : ℝ) * evalT t₁ q ∧
          (t₁.2.1 : ℝ) * evalT t₂ q = (t₂.2.1 : ℝ) * evalT t₁ q := by
        intro q
        have hdetR : (t₁.1 : ℝ) * (t₂.2.1 : ℝ) - (t₁.2.1 : ℝ) * (t₂.1 : ℝ) = 0 := by exact_mod_cast hdet0
        have hv1' : (t₁.1 : ℝ) * v.1 + (t₁.2.1 : ℝ) * v.2 + (t₁.2.2 : ℝ) = 0 := hv1
        have hv2' : (t₂.1 : ℝ) * v.1 + (t₂.2.1 : ℝ) * v.2 + (t₂.2.2 : ℝ) = 0 := hv2
        constructor
        · simp only [evalT]; linear_combination (q.2 - v.2) * hdetR + (t₁.1 : ℝ) * hv2' - (t₂.1 : ℝ) * hv1'
        · simp only [evalT]; linear_combination -(q.1 - v.1) * hdetR + (t₁.2.1 : ℝ) * hv2' - (t₂.2.1 : ℝ) * hv1'
      rcases ht₁_ne with h10 | h20
      · have h10R : (t₁.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h10
        have h2p := (hlin_rel p).1
        have h21 : (t₁.1 : ℝ) * evalT t₂ z₁ = (t₂.1 : ℝ) * evalT t₁ z₁ := (hlin_rel z₁).1
        have ht₂_pos : 0 < (t₂.1 : ℝ) / (t₁.1 : ℝ) := by
          have hp1 := hp_in_P t₁ (hS_sub ht₁S)
          have hp2 := hp_in_P t₂ (hS_sub ht₂S)
          have : (t₂.1 : ℝ) / (t₁.1 : ℝ) = evalT t₂ p / evalT t₁ p := by
            field_simp [h10R]; linarith
          rw [this]; exact div_pos hp2 hp1
        have hz_eq : evalT t₂ z₁ = ((t₂.1 : ℝ) / (t₁.1 : ℝ)) * evalT t₁ z₁ := by
          field_simp [h10R]; linarith
        rw [hz₁0, mul_zero] at hz_eq
        exact (hz₁pos t₂ ht₂S hne.symm).ne' hz_eq
      · have h20R : (t₁.2.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h20
        have h2p := (hlin_rel p).2
        have h21 : (t₁.2.1 : ℝ) * evalT t₂ z₁ = (t₂.2.1 : ℝ) * evalT t₁ z₁ := (hlin_rel z₁).2
        have ht₂_pos : 0 < (t₂.2.1 : ℝ) / (t₁.2.1 : ℝ) := by
          have hp1 := hp_in_P t₁ (hS_sub ht₁S)
          have hp2 := hp_in_P t₂ (hS_sub ht₂S)
          have : (t₂.2.1 : ℝ) / (t₁.2.1 : ℝ) = evalT t₂ p / evalT t₁ p := by
            field_simp [h20R]; linarith
          rw [this]; exact div_pos hp2 hp1
        have hz_eq : evalT t₂ z₁ = ((t₂.2.1 : ℝ) / (t₁.2.1 : ℝ)) * evalT t₁ z₁ := by
          field_simp [h20R]; linarith
        rw [hz₁0, mul_zero] at hz_eq
        exact (hz₁pos t₂ ht₂S hne.symm).ne' hz_eq
    have hmem_pairs : (t₁, t₂) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht₁S, ht₂S⟩, hdet⟩
    have hv_eq : v = pt_of (t₁, t₂) hmem_pairs := hpt_of (t₁, t₂) hmem_pairs v ⟨hv1, hv2⟩
    rw [hv_eq, Finset.mem_coe, Finset.mem_image]
    exact ⟨⟨(t₁, t₂), hmem_pairs⟩, Finset.mem_attach _ _, rfl⟩
  obtain ⟨E_fin, hE_fin_mem⟩ : ∃ E_fin : Finset (ℝ × ℝ), ∀ v, v ∈ E_fin ↔ v ∈ E :=
    ⟨hE_fin.toFinset, fun _ => hE_fin.mem_toFinset⟩
  have hE_ncard : E.ncard = E_fin.card := by
    have hcoe : (E_fin : Set (ℝ × ℝ)) = E := Set.ext hE_fin_mem
    rw [← hcoe, Set.ncard_coe_finset]
  -- Every line t ∈ S_ess contains ≤ 2 points of E_fin
  have hL_le2 : ∀ t ∈ S_ess, (E_fin.filter (fun v => evalT t v = 0)).card ≤ 2 := by
    intro t ht
    by_contra hgt2
    obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, h12, h13, h23⟩ :=
      Finset.two_lt_card.mp (by omega : 2 < (E_fin.filter (fun v => evalT t v = 0)).card)
    have h1E : v₁ ∈ E := (hE_fin_mem v₁).mp (Finset.mem_filter.mp hv₁).1
    have h2E : v₂ ∈ E := (hE_fin_mem v₂).mp (Finset.mem_filter.mp hv₂).1
    have h3E : v₃ ∈ E := (hE_fin_mem v₃).mp (Finset.mem_filter.mp hv₃).1
    have h10 : evalT t v₁ = 0 := (Finset.mem_filter.mp hv₁).2
    have h20 : evalT t v₂ = 0 := (Finset.mem_filter.mp hv₂).2
    have h30 : evalT t v₃ = 0 := (Finset.mem_filter.mp hv₃).2
    have ht_ne : t.1 ≠ 0 ∨ t.2.1 ≠ 0 := (Finset.mem_filter.mp (hS_sub ht)).2.1
    let d : ℝ × ℝ := (-(t.2.1 : ℝ), (t.1 : ℝ))
    have hd_ne : d ≠ 0 := by
      intro h0
      have a := congr_arg Prod.fst h0
      have b := congr_arg Prod.snd h0
      simp only [d, Prod.fst_zero, Prod.snd_zero, neg_eq_zero, Int.cast_eq_zero] at a b
      omega
    -- Write v_i = v_1 + s_i • d
    have hparam : ∀ v, evalT t v = 0 → ∃ s : ℝ, v = v₁ + s • d := by
      intro v hv0
      rcases ht_ne with h1 | h2
      · have h1R : (t.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h1
        refine ⟨(v.2 - v₁.2) / (t.1 : ℝ), ?_⟩
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, d, smul_eq_mul]
          field_simp [h1R]
          have h10' : (t.1 : ℝ) * v₁.1 + (t.2.1 : ℝ) * v₁.2 + (t.2.2 : ℝ) = 0 := h10
          have hv0' : (t.1 : ℝ) * v.1 + (t.2.1 : ℝ) * v.2 + (t.2.2 : ℝ) = 0 := hv0
          linarith
        · simp only [Prod.snd_add, Prod.smul_snd, d, smul_eq_mul]
          field_simp [h1R]; ring
      · have h2R : (t.2.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h2
        refine ⟨-(v.1 - v₁.1) / (t.2.1 : ℝ), ?_⟩
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, d, smul_eq_mul]
          field_simp [h2R]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, d, smul_eq_mul]
          field_simp [h2R]
          have h10' : (t.1 : ℝ) * v₁.1 + (t.2.1 : ℝ) * v₁.2 + (t.2.2 : ℝ) = 0 := h10
          have hv0' : (t.1 : ℝ) * v.1 + (t.2.1 : ℝ) * v.2 + (t.2.2 : ℝ) = 0 := hv0
          linarith
    obtain ⟨s₂, hs₂⟩ := hparam v₂ h20
    obtain ⟨s₃, hs₃⟩ := hparam v₃ h30
    have hs₂0 : s₂ ≠ 0 := fun h => h12 (by simpa [h] using hs₂.symm)
    have hs₃0 : s₃ ≠ 0 := fun h => h13 (by simpa [h] using hs₃.symm)
    have hs23 : s₂ ≠ s₃ := fun h => h23 (by rw [hs₂, hs₃, h])
    have h1v : v₁ = v₁ + (0 : ℝ) • d := (add_zero v₁).symm.trans (by rw [zero_smul])
    rcases lt_trichotomy 0 s₂ with h2p | rfl | h2n
    · rcases lt_trichotomy 0 s₃ with h3p | rfl | h3n
      · rcases lt_trichotomy s₂ s₃ with h23' | rfl | h32'
        · exact extremePoints_not_between hd_ne h2E (hE_sub h1E) (hE_sub h3E) h1v hs₃ hs₂ h2p h23'
        · exact absurd rfl hs23
        · exact extremePoints_not_between hd_ne h3E (hE_sub h1E) (hE_sub h2E) h1v hs₂ hs₃ h3p h32'
      · exact absurd rfl hs₃0
      · exact extremePoints_not_between hd_ne h1E (hE_sub h3E) (hE_sub h2E) hs₃ hs₂ h1v h3n h2p
    · exact absurd rfl hs₂0
    · rcases lt_trichotomy 0 s₃ with h3p | rfl | h3n
      · exact extremePoints_not_between hd_ne h1E (hE_sub h2E) (hE_sub h3E) hs₂ hs₃ h1v h2n h3p
      · exact absurd rfl hs₃0
      · rcases lt_trichotomy s₂ s₃ with h23' | rfl | h32'
        · exact extremePoints_not_between hd_ne h3E (hE_sub h2E) (hE_sub h1E) hs₂ h1v hs₃ h23' h3n
        · exact absurd rfl hs23
        · exact extremePoints_not_between hd_ne h2E (hE_sub h3E) (hE_sub h1E) hs₃ h1v hs₂ h32' h2n
  -- Double counting gives E_fin.card ≤ S_ess.card
  have hE_le_S : E_fin.card ≤ S_ess.card := by
    have hsum1 : 2 * E_fin.card ≤ ∑ v ∈ E_fin, (S_ess.filter (fun t => evalT t v = 0)).card := by
      calc 2 * E_fin.card = ∑ _ ∈ E_fin, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun v hv => hE_ge2 v ((hE_fin_mem v).mp hv)
    have hsum2 : ∑ t ∈ S_ess, (E_fin.filter (fun v => evalT t v = 0)).card ≤ 2 * S_ess.card := by
      calc _ ≤ ∑ _ ∈ S_ess, 2 := Finset.sum_le_sum hL_le2
        _ = 2 * S_ess.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hswap_sum : (∑ v ∈ E_fin, (S_ess.filter (fun t => evalT t v = 0)).card) =
        ∑ t ∈ S_ess, (E_fin.filter (fun v => evalT t v = 0)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    omega
  -- Step C: Lower bound 3 ≤ E_fin.card via Krein-Milman
  have hE_ge3 : 3 ≤ E_fin.card :=
    card_extremePoints_ge_three hp_in_P hP_open rfl hK_compact hK_conv hE_fin_mem
  rw [hcomp_eq]
  change E.ncard = 3 ∨ E.ncard = 4
  rw [hE_ncard]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_261530.main := by
  intro m n p hp
  by_cases hm0 : m = 0
  · subst hm0
    exact Or.inr (faceRegion_zero_left p hp)
  by_cases hn0 : n = 0
  · subst hn0
    -- Symmetry (x, y) ↦ (y, x) reduces faceRegion m 0 to faceRegion 0 m
    let swap : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun q => (q.2, q.1)
        invFun := fun q => (q.2, q.1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hswap_apply : ∀ q : ℝ × ℝ, swap q = (q.2, q.1) := fun _ => rfl
    have hswap_symm : ∀ q : ℝ × ℝ, swap.symm q = (q.2, q.1) := fun _ => rfl
    let hswap_homeo : Homeomorph (ℝ × ℝ) (ℝ × ℝ) := Homeomorph.prodComm ℝ ℝ
    have hborder_swap : swap '' border = border := by
      ext ⟨x, y⟩
      simp only [Set.mem_image, border_mem_iff, hswap_apply, Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨a, b, ⟨⟨ha, hb⟩, hnot⟩, rfl, rfl⟩
        exact ⟨⟨hb, ha⟩, fun ⟨hb', ha'⟩ => hnot ⟨ha', hb'⟩⟩
      · rintro ⟨⟨hx, hy⟩, hnot⟩
        exact ⟨y, x, ⟨⟨hy, hx⟩, fun ⟨hy', hx'⟩ => hnot ⟨hx', hy'⟩⟩, rfl, rfl⟩
    have hface_swap : swap '' faceRegion m 0 = faceRegion 0 m := by
      ext ⟨x, y⟩
      simp only [Set.mem_image, faceRegion, Set.mem_diff, Set.mem_prod, Set.mem_iUnion,
        not_exists, hswap_apply, Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨a, b, ⟨⟨ha, hb⟩, hno⟩, rfl, rfl⟩
        refine ⟨⟨hb, ha⟩, ?_⟩
        rintro L ⟨u, v, w, huv, hu0, hv0, rfl, hbd⟩ hmem
        apply hno {q | (v : ℝ) * q.1 + (u : ℝ) * q.2 + (w : ℝ) = 0}
        · refine ⟨v, u, w, huv.symm, hv0, hu0, rfl, ?_⟩
          have heq_set : ({q | (v : ℝ) * q.1 + (u : ℝ) * q.2 + (w : ℝ) = 0} ∩ border) =
              swap.symm '' ({q | (u : ℝ) * q.1 + (v : ℝ) * q.2 + (w : ℝ) = 0} ∩ border) := by
            ext ⟨z₁, z₂⟩
            simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_image, hswap_symm,
              border_mem_iff, Prod.exists, Prod.mk.injEq]
            constructor
            · rintro ⟨h1, h2, h3⟩
              exact ⟨z₂, z₁, ⟨by linarith, ⟨h2.2, h2.1⟩, fun h => h3 ⟨h.2, h.1⟩⟩, rfl, rfl⟩
            · rintro ⟨a, b, ⟨h1, h2, h3⟩, rfl, rfl⟩
              exact ⟨by linarith, ⟨h2.2, h2.1⟩, fun h => h3 ⟨h.2, h.1⟩⟩
          rw [heq_set, (swap.symm.injective.injOn).encard_image]
          exact hbd
        · simpa [add_comm, add_left_comm] using hmem
      · rintro ⟨⟨hx, hy⟩, hno⟩
        refine ⟨y, x, ⟨⟨hy, hx⟩, ?_⟩, rfl, rfl⟩
        rintro L ⟨u, v, w, huv, hu0, hv0, rfl, hbd⟩ hmem
        apply hno {q | (v : ℝ) * q.1 + (u : ℝ) * q.2 + (w : ℝ) = 0}
        · refine ⟨v, u, w, huv.symm, hv0, hu0, rfl, ?_⟩
          have heq_set : ({q | (v : ℝ) * q.1 + (u : ℝ) * q.2 + (w : ℝ) = 0} ∩ border) =
              swap '' ({q | (u : ℝ) * q.1 + (v : ℝ) * q.2 + (w : ℝ) = 0} ∩ border) := by
            ext ⟨z₁, z₂⟩
            simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_image, hswap_apply,
              border_mem_iff, Prod.exists, Prod.mk.injEq]
            constructor
            · rintro ⟨h1, h2, h3⟩
              exact ⟨z₂, z₁, ⟨by linarith, ⟨h2.2, h2.1⟩, fun h => h3 ⟨h.2, h.1⟩⟩, rfl, rfl⟩
            · rintro ⟨a, b, ⟨h1, h2, h3⟩, rfl, rfl⟩
              exact ⟨by linarith, ⟨h2.2, h2.1⟩, fun h => h3 ⟨h.2, h.1⟩⟩
          rw [heq_set, (swap.injective.injOn).encard_image]
          exact hbd
        · simpa [add_comm, add_left_comm] using hmem
    have hp_swap : swap p ∈ faceRegion 0 m := hface_swap ▸ ⟨p, hp, rfl⟩
    have hcomp_swap : swap '' connectedComponentIn (faceRegion m 0) p =
        connectedComponentIn (faceRegion 0 m) (swap p) := by
      have heq := (hswap_homeo.image_connectedComponentIn (s := faceRegion m 0) (x := p)) hp
      have hfn : (hswap_homeo : ℝ × ℝ → ℝ × ℝ) = swap := funext fun ⟨_, _⟩ => rfl
      rw [hfn, hface_swap] at heq
      exact heq
    have hcl_swap : closure (connectedComponentIn (faceRegion 0 m) (swap p)) =
        swap '' closure (connectedComponentIn (faceRegion m 0) p) := by
      rw [← hcomp_swap]
      have hfn : (hswap_homeo : ℝ × ℝ → ℝ × ℝ) = swap := funext fun ⟨_, _⟩ => rfl
      rw [← hfn]
      exact (hswap_homeo.image_closure _).symm
    have hext_swap : Set.extremePoints ℝ (closure (connectedComponentIn (faceRegion 0 m) (swap p))) =
        swap '' Set.extremePoints ℝ (closure (connectedComponentIn (faceRegion m 0) p)) := by
      rw [hcl_swap]
      exact (image_extremePoints swap _).symm
    have hncard := faceRegion_zero_left (swap p) hp_swap
    rw [hext_swap, Set.ncard_image_of_injective _ swap.injective] at hncard
    exact Or.inr hncard
  exact faceRegion_pos_pos hm0 hn0 p hp
