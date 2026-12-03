import OMAStatements.S_arxiv_2102_06085
import Mathlib

namespace OMA.S_arxiv_2102_06085

open MeasureTheory

private lemma rpow_add_le_add_rpow {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ θ ≤ x ^ θ + y ^ θ := by
  by_cases hx0 : x = 0
  · subst hx0; simp [Real.zero_rpow (ne_of_gt hθ0)]
  · by_cases hy0 : y = 0
    · subst hy0; simp [Real.zero_rpow (ne_of_gt hθ0)]
    · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hyp : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      have hxy : 0 < x + y := by linarith
      have hx1 : x / (x + y) ≤ (x / (x + y)) ^ θ := by
        have h := Real.rpow_le_rpow_of_exponent_ge (div_pos hxp hxy)
          ((div_le_one hxy).mpr (by linarith)) hθ1
        simpa [Real.rpow_one] using h
      have hy1 : y / (x + y) ≤ (y / (x + y)) ^ θ := by
        have h := Real.rpow_le_rpow_of_exponent_ge (div_pos hyp hxy)
          ((div_le_one hxy).mpr (by linarith)) hθ1
        simpa [Real.rpow_one] using h
      have hsum : 1 ≤ (x / (x + y)) ^ θ + (y / (x + y)) ^ θ := by
        have : x / (x + y) + y / (x + y) = 1 := by field_simp [ne_of_gt hxy]
        linarith
      rw [Real.div_rpow (le_of_lt hxp) (le_of_lt hxy),
        Real.div_rpow (le_of_lt hyp) (le_of_lt hxy), ← add_div] at hsum
      exact (one_le_div (Real.rpow_pos_of_pos hxy θ)).mp hsum

private lemma merge_intervals {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {B : Set ℝ} :
    ∀ (n : ℕ) (L : List (ℝ × ℝ)), L.length ≤ n →
      (∀ p ∈ L, p.1 < p.2) →
      (B ⊆ ⋃ p ∈ L, Set.Ioo p.1 p.2) →
      ∃ L' : List (ℝ × ℝ),
        (∀ p ∈ L', p.1 < p.2) ∧
        (B ⊆ ⋃ p ∈ L', Set.Ioo p.1 p.2) ∧
        L'.Pairwise (fun p q => Disjoint (Set.Ioo p.1 p.2) (Set.Ioo q.1 q.2)) ∧
        (L'.map (fun p => (p.2 - p.1) ^ θ)).sum ≤ (L.map (fun p => (p.2 - p.1) ^ θ)).sum := by
  intro n
  induction n with
  | zero =>
    intro L hlen hlt hcov
    have hL : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hL
    exact ⟨[], by simp, hcov, List.Pairwise.nil, le_rfl⟩
  | succ n ih =>
    intro L hlen hlt hcov
    by_cases hpw : L.Pairwise (fun p q => Disjoint (Set.Ioo p.1 p.2) (Set.Ioo q.1 q.2))
    · exact ⟨L, hlt, hcov, hpw, le_rfl⟩
    · have hex : ∃ (i j : Fin L.length), i < j ∧
          ¬ Disjoint (Set.Ioo (L.get i).1 (L.get i).2) (Set.Ioo (L.get j).1 (L.get j).2) := by
        rw [List.pairwise_iff_get] at hpw
        push Not at hpw
        exact hpw
      obtain ⟨i, j, hij, hnd⟩ := hex
      rw [Set.not_disjoint_iff] at hnd
      obtain ⟨z, hzi, hzj⟩ := hnd
      set p := L.get i
      set q := L.get j
      let m : ℝ × ℝ := (min p.1 q.1, max p.2 q.2)
      let rest : List (ℝ × ℝ) :=
        (List.finRange L.length).filterMap fun k =>
          if k = i ∨ k = j then none else some (L.get k)
      let L1 : List (ℝ × ℝ) := m :: rest
      have hperm : L.Perm (p :: q :: rest) := by
        have hfin : (List.finRange L.length).Perm
            (i :: j :: (List.finRange L.length).filter (fun k => ¬ (k = i ∨ k = j))) := by
          have hnodup : (List.finRange L.length).Nodup := List.nodup_finRange _
          have hnodup2 : (i :: j :: (List.finRange L.length).filter
              (fun k => ¬ (k = i ∨ k = j))).Nodup := by
            rw [List.nodup_cons, List.nodup_cons]
            refine ⟨?_, ?_, hnodup.filter _⟩
            · simp [ne_of_lt hij]
            · simp
          exact (List.perm_ext_iff_of_nodup hnodup hnodup2).mpr fun k => by
            simp only [List.mem_finRange, List.mem_cons, List.mem_filter, true_and, true_iff]
            by_cases hki : k = i
            · exact Or.inl hki
            · by_cases hkj : k = j
              · exact Or.inr (Or.inl hkj)
              · exact Or.inr (Or.inr ⟨hki, hkj⟩)
        have hmap := hfin.map L.get
        rw [List.map_get_finRange] at hmap
        have hrest_eq : rest = ((List.finRange L.length).filter
            (fun k => ¬ (k = i ∨ k = j))).map L.get := by
          dsimp only [rest]
          induction List.finRange L.length with
          | nil => rfl
          | cons k ks ihk =>
            by_cases hk : k = i ∨ k = j
            · simp [hk, ihk]
            · simp [hk, ihk]
        simpa [hrest_eq, p, q] using hmap
      have hlen1 : L1.length ≤ n := by
        have h1 : L.length = rest.length + 2 := by
          have := hperm.length_eq
          simp only [List.length_cons] at this
          omega
        have h2 : L1.length = rest.length + 1 := rfl
        omega
      have hlt1 : ∀ r ∈ L1, r.1 < r.2 := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hrest
        · dsimp only [m]
          exact lt_trans (lt_of_le_of_lt (min_le_left _ _) hzi.1)
            (lt_of_lt_of_le hzi.2 (le_max_left _ _))
        · exact hlt r (hperm.mem_iff.mpr (List.mem_cons_of_mem p (List.mem_cons_of_mem q hrest)))
      have hcov1 : B ⊆ ⋃ r ∈ L1, Set.Ioo r.1 r.2 := by
        intro x hx
        have hxL := hcov hx
        rw [Set.mem_iUnion₂] at hxL
        obtain ⟨r, hrL, hxr⟩ := hxL
        have hr' := hperm.mem_iff.mp hrL
        rw [Set.mem_iUnion₂]
        rcases List.mem_cons.mp hr' with rfl | hr''
        · refine ⟨m, List.mem_cons_self, ?_⟩
          exact ⟨lt_of_le_of_lt (min_le_left _ _) hxr.1, lt_of_lt_of_le hxr.2 (le_max_left _ _)⟩
        · rcases List.mem_cons.mp hr'' with rfl | hrest
          · refine ⟨m, List.mem_cons_self, ?_⟩
            exact ⟨lt_of_le_of_lt (min_le_right _ _) hxr.1, lt_of_lt_of_le hxr.2 (le_max_right _ _)⟩
          · exact ⟨r, List.mem_cons_of_mem m hrest, hxr⟩
      have hsum1 : (L1.map (fun r => (r.2 - r.1) ^ θ)).sum ≤
          (L.map (fun r => (r.2 - r.1) ^ θ)).sum := by
        have hLsum : (L.map (fun r => (r.2 - r.1) ^ θ)).sum =
            (p.2 - p.1) ^ θ + (q.2 - q.1) ^ θ + (rest.map (fun r => (r.2 - r.1) ^ θ)).sum := by
          rw [(hperm.map _).sum_eq]
          simp [add_assoc]
        have hL1sum : (L1.map (fun r => (r.2 - r.1) ^ θ)).sum =
            (m.2 - m.1) ^ θ + (rest.map (fun r => (r.2 - r.1) ^ θ)).sum := by
          simp [L1]
        rw [hLsum, hL1sum]
        have hpq_le : m.2 - m.1 ≤ (p.2 - p.1) + (q.2 - q.1) := by
          dsimp only [m]
          have hp1 : p.1 < z := hzi.1
          have hp2 : z < p.2 := hzi.2
          have hq1 : q.1 < z := hzj.1
          have hq2 : z < q.2 := hzj.2
          rcases le_total p.1 q.1 with h1 | h1 <;> rcases le_total p.2 q.2 with h2 | h2
          · rw [min_eq_left h1, max_eq_right h2]; linarith
          · rw [min_eq_left h1, max_eq_left h2]; linarith
          · rw [min_eq_right h1, max_eq_right h2]; linarith
          · rw [min_eq_right h1, max_eq_left h2]; linarith
        have hm0 : 0 ≤ m.2 - m.1 := by
          dsimp only [m]
          have := lt_trans (lt_of_le_of_lt (min_le_left _ _) hzi.1)
            (lt_of_lt_of_le hzi.2 (le_max_left _ _))
          linarith
        have hpow : (m.2 - m.1) ^ θ ≤ (p.2 - p.1) ^ θ + (q.2 - q.1) ^ θ := by
          calc (m.2 - m.1) ^ θ ≤ ((p.2 - p.1) + (q.2 - q.1)) ^ θ :=
                Real.rpow_le_rpow hm0 hpq_le (le_of_lt hθ0)
            _ ≤ (p.2 - p.1) ^ θ + (q.2 - q.1) ^ θ :=
                rpow_add_le_add_rpow hθ0 hθ1 (by linarith [hzi.1, hzi.2]) (by linarith [hzj.1, hzj.2])
        linarith
      obtain ⟨L', h1, h2, h3, h4⟩ := ih L1 hlen1 hlt1 hcov1
      exact ⟨L', h1, h2, h3, le_trans h4 hsum1⟩

private lemma bound_on_interval {T : ℝ} {θ C : NNReal} {e : ℝ → ℝ} {B : Set ℝ}
    (hhold : HolderOnWith C θ e (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Icc 0 T \ B, HasDerivWithinAt e 0 (Set.Icc 0 T) t)
    {S : Finset (ℝ × ℝ)}
    (hlt : ∀ p ∈ S, p.1 < p.2)
    (hcov : B ⊆ ⋃ p ∈ S, Set.Ioo p.1 p.2)
    (hpw : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (Set.Ioo p.1 p.2) (Set.Ioo q.1 q.2)) :
    ∀ (k : ℕ) (u v : ℝ), 0 ≤ u → u ≤ v → v ≤ T →
      (S.filter (fun p => p.1 < v ∧ u < p.2)).card ≤ k →
      |e v - e u| ≤ (C : ℝ) *
        ∑ p ∈ S.filter (fun p => p.1 < v ∧ u < p.2), (p.2 - p.1) ^ (θ : ℝ) := by
  classical
  intro k
  induction k with
  | zero =>
    intro u v hu huv hv hcard
    have hemp : S.filter (fun p => p.1 < v ∧ u < p.2) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    rw [hemp, Finset.sum_empty, mul_zero]
    have hdisjB : ∀ x ∈ Set.Ioo u v, x ∉ B := by
      intro x hx hxB
      have hxS := hcov hxB
      rw [Set.mem_iUnion₂] at hxS
      obtain ⟨p, hpS, hxp⟩ := hxS
      have hmem : p ∈ S.filter (fun p => p.1 < v ∧ u < p.2) :=
        Finset.mem_filter.mpr ⟨hpS, lt_trans hxp.1 hx.2, lt_trans hx.1 hxp.2⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty p hmem
    have hcont : ContinuousOn e (Set.Icc u v) :=
      hhold.continuousOn.mono (Set.Icc_subset_Icc hu hv)
    have hder : ∀ x ∈ Set.Ioo u v, HasDerivAt e 0 x := fun x hx => by
      have hxIcc : x ∈ Set.Icc 0 T := ⟨le_trans hu (le_of_lt hx.1), le_trans (le_of_lt hx.2) hv⟩
      have hdw := hderiv x ⟨hxIcc, hdisjB x hx⟩
      have hmem_nhds : Set.Icc 0 T ∈ nhds x :=
        Icc_mem_nhds (lt_of_le_of_lt hu hx.1) (lt_of_lt_of_le hx.2 hv)
      exact hdw.hasDerivAt hmem_nhds
    have heq : e v = e u := by
      rcases eq_or_lt_of_le huv with rfl | hltuv
      · rfl
      · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope e (fun _ => 0) hltuv hcont hder
        have hne : v - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt hltuv)
        exact sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right hne)
    rw [heq, sub_self, abs_zero]
  | succ k ih =>
    intro u v hu huv hv hcard
    set Suv := S.filter (fun p => p.1 < v ∧ u < p.2)
    by_cases hemp : Suv = ∅
    · have h0 : Suv.card ≤ k := by rw [hemp]; simp
      exact ih u v hu huv hv h0
    · obtain ⟨p, hp_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp_mem).1
      have hp_cond : p.1 < v ∧ u < p.2 := (Finset.mem_filter.mp hp_mem).2
      have hp_lt : p.1 < p.2 := hlt p hpS
      set u' : ℝ := max u p.1
      set v' : ℝ := min v p.2
      have huu' : u ≤ u' := le_max_left _ _
      have hu'v' : u' < v' := max_lt_iff.mpr
        ⟨lt_min (by linarith [hp_cond.1, hp_cond.2, hp_lt, huv]) hp_cond.2,
          lt_min hp_cond.1 hp_lt⟩
      have hv'v : v' ≤ v := min_le_left _ _
      have hu'0 : 0 ≤ u' := le_trans hu huu'
      have hv'T : v' ≤ T := le_trans hv'v hv
      have hu'T : u' ≤ T := le_trans (le_of_lt hu'v') hv'T
      have hv'0 : 0 ≤ v' := le_trans hu'0 (le_of_lt hu'v')
      set S1 := S.filter (fun q => q.1 < u' ∧ u < q.2)
      set S2 := S.filter (fun q => q.1 < v ∧ v' < q.2)
      have hS1_p : ∀ q ∈ S1, q.2 ≤ p.1 := fun q hq => by
        have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
        have hqc : q.1 < u' ∧ u < q.2 := (Finset.mem_filter.mp hq).2
        have hqp1 : q.1 < p.1 := by
          rcases le_total u p.1 with hup | hpu
          · simpa [u', max_eq_right hup] using hqc.1
          · have : u' = u := max_eq_left hpu
            rw [this] at hqc; linarith
        have hqne : q ≠ p := fun h => by rw [h] at hqp1; exact lt_irrefl _ hqp1
        have hdj := hpw q hqS p hpS hqne
        by_contra hgt
        push Not at hgt
        have hmid : (p.1 + min q.2 p.2) / 2 ∈ Set.Ioo q.1 q.2 ∩ Set.Ioo p.1 p.2 := by
          have hm : p.1 < min q.2 p.2 := lt_min hgt hp_lt
          refine ⟨⟨by linarith, by linarith [min_le_left q.2 p.2]⟩,
            ⟨by linarith, by linarith [min_le_right q.2 p.2]⟩⟩
        exact Set.disjoint_left.mp hdj hmid.1 hmid.2
      have hS2_p : ∀ q ∈ S2, p.2 ≤ q.1 := fun q hq => by
        have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
        have hqc : q.1 < v ∧ v' < q.2 := (Finset.mem_filter.mp hq).2
        have hpq2 : p.2 < q.2 := by
          rcases le_total v p.2 with hvp | hpv
          · have : v' = v := min_eq_left hvp
            rw [this] at hqc; linarith
          · simpa [v', min_eq_right hpv] using hqc.2
        have hqne : q ≠ p := fun h => by rw [h] at hpq2; exact lt_irrefl _ hpq2
        have hdj := hpw q hqS p hpS hqne
        by_contra hlt'
        push Not at hlt'
        have hmid : (max q.1 p.1 + p.2) / 2 ∈ Set.Ioo q.1 q.2 ∩ Set.Ioo p.1 p.2 := by
          have hm : max q.1 p.1 < p.2 := max_lt hlt' hp_lt
          refine ⟨⟨by linarith [le_max_left q.1 p.1], by linarith⟩,
            ⟨by linarith [le_max_right q.1 p.1], by linarith⟩⟩
        exact Set.disjoint_left.mp hdj hmid.1 hmid.2
      have hS1_sub : S1 ⊆ Suv.erase p := by
        intro q hq
        have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
        have hqc : q.1 < u' ∧ u < q.2 := (Finset.mem_filter.mp hq).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hqS, lt_of_lt_of_le hqc.1 (le_trans (le_of_lt hu'v') hv'v), hqc.2⟩⟩
        intro hqp
        rw [hqp] at hq
        linarith [hS1_p p hq]
      have hS2_sub : S2 ⊆ Suv.erase p := by
        intro q hq
        have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
        have hqc : q.1 < v ∧ v' < q.2 := (Finset.mem_filter.mp hq).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hqS, hqc.1, lt_of_le_of_lt (le_trans huu' (le_of_lt hu'v')) hqc.2⟩⟩
        intro hqp
        rw [hqp] at hq
        linarith [hS2_p p hq]
      have hS12_disj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        have hqS : q ∈ S := (Finset.mem_filter.mp hq1).1
        linarith [hS1_p q hq1, hS2_p q hq2, hlt q hqS]
      have hcard_er : (Suv.erase p).card ≤ k := by
        have := Finset.card_erase_of_mem hp_mem
        omega
      have hb1 : |e u' - e u| ≤ (C : ℝ) * ∑ q ∈ S1, (q.2 - q.1) ^ (θ : ℝ) :=
        ih u u' hu huu' hu'T (le_trans (Finset.card_le_card hS1_sub) hcard_er)
      have hb2 : |e v - e v'| ≤ (C : ℝ) * ∑ q ∈ S2, (q.2 - q.1) ^ (θ : ℝ) :=
        ih v' v hv'0 hv'v hv (le_trans (Finset.card_le_card hS2_sub) hcard_er)
      have hbmid : |e v' - e u'| ≤ (C : ℝ) * (p.2 - p.1) ^ (θ : ℝ) := by
        have hd := hhold.dist_le (x := v') ⟨hv'0, hv'T⟩ (y := u') ⟨hu'0, hu'T⟩
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hu'v'))] at hd
        have hle : v' - u' ≤ p.2 - p.1 := by linarith [le_max_right u p.1, min_le_right v p.2]
        have hpow : (v' - u') ^ (θ : ℝ) ≤ (p.2 - p.1) ^ (θ : ℝ) :=
          Real.rpow_le_rpow (sub_nonneg.mpr (le_of_lt hu'v')) hle θ.coe_nonneg
        exact le_trans hd (mul_le_mul_of_nonneg_left hpow C.coe_nonneg)
      have hsum_le : (∑ q ∈ S1, (q.2 - q.1) ^ (θ : ℝ)) + (∑ q ∈ S2, (q.2 - q.1) ^ (θ : ℝ)) +
          (p.2 - p.1) ^ (θ : ℝ) ≤ ∑ q ∈ Suv, (q.2 - q.1) ^ (θ : ℝ) := by
        rw [← Finset.sum_union hS12_disj]
        have hsub : S1 ∪ S2 ⊆ Suv.erase p := Finset.union_subset hS1_sub hS2_sub
        have h1 : ∑ q ∈ S1 ∪ S2, (q.2 - q.1) ^ (θ : ℝ) ≤
            ∑ q ∈ Suv.erase p, (q.2 - q.1) ^ (θ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => by
            have hqS : q ∈ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1
            exact Real.rpow_nonneg (by linarith [hlt q hqS]) _
        have h2 : (∑ q ∈ Suv.erase p, (q.2 - q.1) ^ (θ : ℝ)) + (p.2 - p.1) ^ (θ : ℝ) =
            ∑ q ∈ Suv, (q.2 - q.1) ^ (θ : ℝ) :=
          Finset.sum_erase_add Suv (fun q => (q.2 - q.1) ^ (θ : ℝ)) hp_mem
        linarith
      have htri : |e v - e u| ≤ |e u' - e u| + |e v' - e u'| + |e v - e v'| := by
        have h1 : e v - e u = (e u' - e u) + (e v' - e u') + (e v - e v') := by ring
        rw [h1]
        exact le_trans (abs_add_le _ _) (add_le_add_right (abs_add_le _ _) _)
      have hCmul : (C : ℝ) * ((∑ q ∈ S1, (q.2 - q.1) ^ (θ : ℝ)) +
          (∑ q ∈ S2, (q.2 - q.1) ^ (θ : ℝ)) + (p.2 - p.1) ^ (θ : ℝ)) ≤
          (C : ℝ) * ∑ q ∈ Suv, (q.2 - q.1) ^ (θ : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le C.coe_nonneg
      linarith

theorem solution_aux : type_of% @OMA.S_arxiv_2102_06085.main := by
  classical
  intro T θ e B hθ0 hθ1 hhold_ex hBclosed hBsub hBzero hderiv t ht
  obtain ⟨C, hhold⟩ := hhold_ex
  have hθ0R : (0 : ℝ) < (θ : ℝ) := NNReal.coe_pos.mpr hθ0
  have hθ1R : (θ : ℝ) ≤ 1 := le_of_lt (by exact_mod_cast hθ1)
  have hBcomp : IsCompact B := isCompact_Icc.of_isClosed_subset hBclosed hBsub
  suffices hzero : ∀ ε : ℝ, 0 < ε → |e t - e 0| ≤ ε by
    have habs : |e t - e 0| = 0 := by
      by_contra hne
      have hpos : 0 < |e t - e 0| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      have := hzero (|e t - e 0| / 2) (by linarith)
      linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  intro ε hε
  set η : ℝ := ε / ((C : ℝ) + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hlt_haus : μH[(θ : ℝ)] B < ENNReal.ofReal (η / 2) := by
    rw [hBzero]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  rw [Measure.hausdorffMeasure_apply] at hlt_haus
  have hinf_lt : (⨅ (t_1 : ℕ → Set ℝ) (_ : B ⊆ ⋃ n, t_1 n) (_ : ∀ n, Metric.ediam (t_1 n) ≤ 1),
      ∑' n, Metric.ediam (t_1 n) ^ (θ : ℝ)) < ENNReal.ofReal (η / 2) :=
    lt_of_le_of_lt (le_iSup₂_of_le (1 : ENNReal) (zero_lt_one) le_rfl) hlt_haus
  simp only [iInf_lt_iff] at hinf_lt
  obtain ⟨U, hUcov, hUdiam, hUsum⟩ := hinf_lt
  let eps : ℕ → ℝ := fun n => ((η / 2 ^ (n + 3)) ^ ((θ : ℝ)⁻¹)) / 2
  have heps_pos : ∀ n, 0 < eps n := fun n => by
    dsimp only [eps]
    have : 0 < η / 2 ^ (n + 3) := by positivity
    positivity
  have heps_pow : ∀ n, (2 * eps n) ^ (θ : ℝ) = η / 2 ^ (n + 3) := fun n => by
    dsimp only [eps]
    have h2 : 2 * (((η / 2 ^ (n + 3)) ^ ((θ : ℝ)⁻¹)) / 2) = (η / 2 ^ (n + 3)) ^ ((θ : ℝ)⁻¹) := by
      ring
    rw [h2, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ (ne_of_gt hθ0R), Real.rpow_one]
  let a : ℕ → ℝ := fun n => sInf (U n) - eps n
  let b : ℕ → ℝ := fun n => sSup (U n) + eps n
  have hU_bdd : ∀ n, Bornology.IsBounded (U n) := fun n =>
    Metric.isBounded_iff_ediam_ne_top.mpr (ne_top_of_le_ne_top ENNReal.one_ne_top (hUdiam n))
  have hU_sub_Ioo : ∀ n, U n ⊆ Set.Ioo (a n) (b n) := fun n x hx => by
    have hbdd := hU_bdd n
    have h1 : sInf (U n) ≤ x := csInf_le hbdd.bddBelow hx
    have h2 : x ≤ sSup (U n) := le_csSup hbdd.bddAbove hx
    exact ⟨by dsimp only [a]; linarith [heps_pos n], by dsimp only [b]; linarith [heps_pos n]⟩
  have hlen_le : ∀ n, (U n).Nonempty →
      (b n - a n) ^ (θ : ℝ) ≤ (Metric.ediam (U n)).toReal ^ (θ : ℝ) + η / 2 ^ (n + 3) := by
    intro n hne
    have hbdd := hU_bdd n
    have hdiam_eq : (Metric.ediam (U n)).toReal = Metric.diam (U n) := rfl
    have hsup_sub : sSup (U n) - sInf (U n) ≤ Metric.diam (U n) := by
      have hle : ∀ x ∈ U n, x ≤ sInf (U n) + Metric.diam (U n) := fun x hx => by
        have hle_inf : ∀ y ∈ U n, x - Metric.diam (U n) ≤ y := fun y hy => by
          have hd : dist x y ≤ Metric.diam (U n) := Metric.dist_le_diam_of_mem hbdd hx hy
          rw [Real.dist_eq] at hd
          linarith [le_abs_self (x - y)]
        have : x - Metric.diam (U n) ≤ sInf (U n) := le_csInf hne hle_inf
        linarith
      have hsup : sSup (U n) ≤ sInf (U n) + Metric.diam (U n) := csSup_le hne hle
      linarith
    have hba_le : b n - a n ≤ Metric.diam (U n) + 2 * eps n := by
      dsimp only [a, b]; linarith
    have hba_nn : 0 ≤ b n - a n := by
      obtain ⟨x, hx⟩ := hne
      have := hU_sub_Ioo n hx
      linarith [this.1, this.2]
    calc (b n - a n) ^ (θ : ℝ)
        ≤ (Metric.diam (U n) + 2 * eps n) ^ (θ : ℝ) :=
          Real.rpow_le_rpow hba_nn hba_le (le_of_lt hθ0R)
      _ ≤ Metric.diam (U n) ^ (θ : ℝ) + (2 * eps n) ^ (θ : ℝ) :=
          rpow_add_le_add_rpow hθ0R hθ1R Metric.diam_nonneg (by linarith [heps_pos n])
      _ = (Metric.ediam (U n)).toReal ^ (θ : ℝ) + η / 2 ^ (n + 3) := by
          rw [hdiam_eq, heps_pow]
  have hBcov_open : B ⊆ ⋃ n : {n : ℕ // (U n).Nonempty}, Set.Ioo (a n.1) (b n.1) := by
    intro x hx
    have hxU := hUcov hx
    rw [Set.mem_iUnion] at hxU
    obtain ⟨n, hxn⟩ := hxU
    exact Set.mem_iUnion.mpr ⟨⟨n, ⟨x, hxn⟩⟩, hU_sub_Ioo n hxn⟩
  obtain ⟨F, hFcov⟩ := hBcomp.elim_finite_subcover
    (fun n : {n : ℕ // (U n).Nonempty} => Set.Ioo (a n.1) (b n.1))
    (fun _ => isOpen_Ioo) hBcov_open
  let L0 : List (ℝ × ℝ) := F.toList.map (fun n => (a n.1, b n.1))
  have hL0_lt : ∀ p ∈ L0, p.1 < p.2 := by
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨n, _, rfl⟩ := hp
    obtain ⟨x, hx⟩ := n.2
    have := hU_sub_Ioo n.1 hx
    linarith [this.1, this.2]
  have hL0_cov : B ⊆ ⋃ p ∈ L0, Set.Ioo p.1 p.2 := by
    intro x hx
    have hxF := hFcov hx
    rw [Set.mem_iUnion₂] at hxF
    obtain ⟨n, hnF, hxn⟩ := hxF
    exact Set.mem_iUnion₂.mpr ⟨(a n.1, b n.1),
      List.mem_map.mpr ⟨n, Finset.mem_toList.mpr hnF, rfl⟩, hxn⟩
  have hL0_sum : (L0.map (fun p => (p.2 - p.1) ^ (θ : ℝ))).sum ≤ η := by
    have hmap : (L0.map (fun p => (p.2 - p.1) ^ (θ : ℝ))).sum =
        ∑ n ∈ F, (b n.1 - a n.1) ^ (θ : ℝ) := by
      dsimp only [L0]
      rw [List.map_map]
      simpa [Function.comp_def] using (Finset.sum_toList F (fun n => (b n.1 - a n.1) ^ (θ : ℝ))).symm
    rw [hmap]
    have hsum1 : ∑ n ∈ F, (b n.1 - a n.1) ^ (θ : ℝ) ≤
        ∑ n ∈ F, ((Metric.ediam (U n.1)).toReal ^ (θ : ℝ) + η / 2 ^ (n.1 + 3)) :=
      Finset.sum_le_sum fun n _ => hlen_le n.1 n.2
    rw [Finset.sum_add_distrib] at hsum1
    let FN : Finset ℕ := F.image Subtype.val
    have hinj : Set.InjOn Subtype.val (F : Set {n : ℕ // (U n).Nonempty}) :=
      fun _ _ _ _ h => Subtype.ext h
    have hdiam_sum : ∑ n ∈ F, (Metric.ediam (U n.1)).toReal ^ (θ : ℝ) ≤ η / 2 := by
      have h1 : ∑ n ∈ F, (Metric.ediam (U n.1)).toReal ^ (θ : ℝ) =
          ∑ m ∈ FN, (Metric.ediam (U m)).toReal ^ (θ : ℝ) :=
        (Finset.sum_image hinj).symm
      rw [h1]
      have henn : ENNReal.ofReal (∑ m ∈ FN, (Metric.ediam (U m)).toReal ^ (θ : ℝ)) ≤
          ENNReal.ofReal (η / 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)]
        have hterm : ∀ m ∈ FN,
            ENNReal.ofReal ((Metric.ediam (U m)).toReal ^ (θ : ℝ)) =
            Metric.ediam (U m) ^ (θ : ℝ) := fun m _ => by
          have hnt : Metric.ediam (U m) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hUdiam m)
          rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (le_of_lt hθ0R),
            ENNReal.ofReal_toReal hnt]
        rw [Finset.sum_congr rfl hterm]
        exact le_trans (ENNReal.sum_le_tsum FN) (le_of_lt hUsum)
      exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp henn
    have heps_sum : ∑ n ∈ F, η / 2 ^ (n.1 + 3) ≤ η / 2 := by
      have h1 : ∑ n ∈ F, η / 2 ^ (n.1 + 3) = ∑ m ∈ FN, η / 2 ^ (m + 3) :=
        (Finset.sum_image hinj).symm
      rw [h1]
      have hsumm : Summable (fun m : ℕ => η / 2 ^ (m + 3)) := by
        have hg := (summable_geometric_two).mul_left (η / 8)
        refine hg.congr fun m => ?_
        rw [pow_add]; ring
      have hle_tsum : ∑ m ∈ FN, η / 2 ^ (m + 3) ≤ ∑' m : ℕ, η / 2 ^ (m + 3) :=
        hsumm.sum_le_tsum FN (fun m _ => by positivity)
      have htsum_eq : ∑' m : ℕ, η / 2 ^ (m + 3) = η / 4 := by
        have hrew : (fun m : ℕ => η / 2 ^ (m + 3)) = fun m => (η / 8) * ((1 / 2 : ℝ) ^ m) := by
          funext m; rw [pow_add, one_div, inv_pow]; ring
        rw [hrew, tsum_mul_left, tsum_geometric_two]
        ring
      linarith
    linarith
  obtain ⟨L', hL'lt, hL'cov, hL'pw, hL'sum⟩ :=
    merge_intervals hθ0R hθ1R L0.length L0 le_rfl hL0_lt hL0_cov
  let S : Finset (ℝ × ℝ) := L'.toFinset
  have hS_lt : ∀ p ∈ S, p.1 < p.2 := fun p hp => hL'lt p (List.mem_toFinset.mp hp)
  have hS_cov : B ⊆ ⋃ p ∈ S, Set.Ioo p.1 p.2 := by
    intro x hx
    have hxL := hL'cov hx
    rw [Set.mem_iUnion₂] at hxL ⊢
    obtain ⟨p, hp, hxp⟩ := hxL
    exact ⟨p, List.mem_toFinset.mpr hp, hxp⟩
  have hS_pw : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (Set.Ioo p.1 p.2) (Set.Ioo q.1 q.2) := by
    intro p hp q hq hne
    have hpw' := List.pairwise_iff_get.mp hL'pw
    obtain ⟨ip, hip⟩ := List.get_of_mem (List.mem_toFinset.mp hp)
    obtain ⟨iq, hiq⟩ := List.get_of_mem (List.mem_toFinset.mp q hq)
    rcases lt_trichotomy ip iq with hlt' | rfl | hgt'
    · simpa [hip, hiq] using hpw' ip iq hlt'
    · exact absurd (hip.symm.trans hiq) hne
    · exact (by simpa [hip, hiq] using hpw' iq ip hgt').symm
  have hS_sum : ∑ p ∈ S, (p.2 - p.1) ^ (θ : ℝ) ≤ (L'.map (fun p => (p.2 - p.1) ^ (θ : ℝ))).sum := by
    have hsub : ∀ M : List (ℝ × ℝ), (∀ p ∈ M, 0 ≤ (p.2 - p.1) ^ (θ : ℝ)) →
        ∑ p ∈ M.toFinset, (p.2 - p.1) ^ (θ : ℝ) ≤ (M.map (fun p => (p.2 - p.1) ^ (θ : ℝ))).sum := by
      intro M hMnn
      induction M with
      | nil => simp
      | cons x xs ihM =>
        simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
        have hxnn : 0 ≤ (x.2 - x.1) ^ (θ : ℝ) := hMnn x List.mem_cons_self
        have ih' := ihM fun y hy => hMnn y (List.mem_cons_of_mem x hy)
        by_cases hx : x ∈ xs.toFinset
        · rw [Finset.insert_eq_of_mem hx]; linarith
        · rw [Finset.sum_insert hx]; linarith
    exact hsub L' fun p hp => Real.rpow_nonneg (by linarith [hL'lt p hp]) _
  have hbound := bound_on_interval hhold hderiv hS_lt hS_cov hS_pw S.card 0 t le_rfl ht.1 ht.2
    (Finset.card_le_card (Finset.filter_subset _ _))
  have hfilt_le : ∑ p ∈ S.filter (fun p => p.1 < t ∧ 0 < p.2), (p.2 - p.1) ^ (θ : ℝ) ≤
      ∑ p ∈ S, (p.2 - p.1) ^ (θ : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
      Real.rpow_nonneg (by linarith [hS_lt p hp]) _
  have htotal : (C : ℝ) * ∑ p ∈ S, (p.2 - p.1) ^ (θ : ℝ) ≤ ε := by
    have h1 : ∑ p ∈ S, (p.2 - p.1) ^ (θ : ℝ) ≤ η := le_trans hS_sum (le_trans hL'sum hL0_sum)
    have h2 : (C : ℝ) * ∑ p ∈ S, (p.2 - p.1) ^ (θ : ℝ) ≤ (C : ℝ) * η :=
      mul_le_mul_of_nonneg_left h1 C.coe_nonneg
    have h3 : (C : ℝ) * η ≤ ε := by
      dsimp only [η]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [C.coe_nonneg]
    linarith
  have hCfilt : (C : ℝ) * ∑ p ∈ S.filter (fun p => p.1 < t ∧ 0 < p.2), (p.2 - p.1) ^ (θ : ℝ) ≤
      (C : ℝ) * ∑ p ∈ S, (p.2 - p.1) ^ (θ : ℝ) :=
    mul_le_mul_of_nonneg_left hfilt_le C.coe_nonneg
  linarith

end OMA.S_arxiv_2102_06085

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_06085.main := OMA.S_arxiv_2102_06085.solution_aux
