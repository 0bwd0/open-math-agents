import OMAStatements.S_mo_324546

open OMA.S_mo_324546

private lemma pairwise_ge_cons_iff {j : ℕ} {xs : List ℕ} :
    (j :: xs).Pairwise (fun a b => b ≤ a) ↔
      xs.headD 0 ≤ j ∧ xs.Pairwise (fun a b => b ≤ a) := by
  cases xs with
  | nil => simp
  | cons q xs' =>
    simp only [List.pairwise_cons, List.headD_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨hq, _⟩, hpw⟩
      exact ⟨hq, hpw⟩
    · rintro ⟨hq, hq_all, hpw⟩
      exact ⟨⟨hq, fun a ha => (hq_all a ha).trans hq⟩, hq_all, hpw⟩

private lemma mem_rowShapes_iff : ∀ (bs : List (ℕ × ℕ)), IsYoungInterval bs →
    ∀ (j : ℕ) (x : List ℕ),
      x ∈ rowShapes bs j ↔
        x.length = bs.length ∧
        x.Pairwise (fun a b => b ≤ a) ∧
        (∀ i : Fin bs.length, (bs[i]).1 ≤ x.getD i.1 0 ∧ x.getD i.1 0 ≤ (bs[i]).2) ∧
        x.headD 0 = j := by
  intro bs hbs
  induction bs with
  | nil =>
    intro j x
    simp only [rowShapes, List.length_nil, List.length_eq_zero_iff]
    constructor
    · intro hx
      split_ifs at hx with hj
      · subst hj
        simp only [Finset.mem_singleton] at hx
        subst hx
        exact ⟨rfl, List.Pairwise.nil, fun i => Fin.elim0 i, rfl⟩
      · simp at hx
    · rintro ⟨hx0, _, _, hhead⟩
      subst hx0
      simp only [List.headD_nil] at hhead
      subst hhead
      simp
  | cons b bs' ih =>
    rcases b with ⟨lo, hi⟩
    have hbs' : IsYoungInterval bs' :=
      ⟨(List.pairwise_cons.mp hbs.1).2, (List.pairwise_cons.mp hbs.2.1).2,
        fun p hp => hbs.2.2 p (List.mem_cons_of_mem _ hp)⟩
    intro j x
    simp only [rowShapes]
    split_ifs with hj
    · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨q, hq, xs, hxs, rfl⟩
        obtain ⟨hlen, hpw, hbnd, hhead⟩ := (ih hbs' q xs).1 hxs
        refine ⟨by simp [hlen], pairwise_ge_cons_iff.mpr ⟨by omega, hpw⟩, ?_, rfl⟩
        intro i
        cases i with
        | mk iv ilt =>
          cases iv with
          | zero => simpa using hj
          | succ k =>
            have hk : k < bs'.length := by simp at ilt; exact ilt
            simpa [Fin.getElem_fin] using hbnd ⟨k, hk⟩
      · rintro ⟨hlen, hpw, hbnd, hhead⟩
        cases x with
        | nil => simp at hlen
        | cons a xs =>
          simp only [List.headD_cons] at hhead
          subst hhead
          rw [pairwise_ge_cons_iff] at hpw
          refine ⟨xs.headD 0, Nat.lt_succ_of_le hpw.1, xs, (ih hbs' (xs.headD 0) xs).2 ?_, rfl⟩
          refine ⟨by simpa using hlen, hpw.2, fun i' => ?_, rfl⟩
          simpa using hbnd i'.succ
    · constructor
      · intro hx; simp at hx
      · rintro ⟨hlen, _, hbnd, hhead⟩
        cases x with
        | nil => simp at hlen
        | cons a xs =>
          simp only [List.headD_cons] at hhead
          subst hhead
          have h0 := hbnd ⟨0, by simp⟩
          simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getD_cons_zero] at h0
          exact absurd h0 hj

private lemma mem_intervalRows_iff (bs : List (ℕ × ℕ)) (hbs : IsYoungInterval bs) (x : List ℕ) :
    x ∈ intervalRows bs ↔
      x.length = bs.length ∧
      x.Pairwise (fun a b => b ≤ a) ∧
      (∀ i : Fin bs.length, (bs[i]).1 ≤ x.getD i.1 0 ∧ x.getD i.1 0 ≤ (bs[i]).2) := by
  simp only [intervalRows, Finset.mem_biUnion, heights, Finset.mem_range]
  constructor
  · rintro ⟨j, _, hx⟩
    obtain ⟨h1, h2, h3, -⟩ := (mem_rowShapes_iff bs hbs j x).1 hx
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨x.headD 0, ?_, (mem_rowShapes_iff bs hbs (x.headD 0) x).2 ⟨h1, h2, h3, rfl⟩⟩
    cases bs with
    | nil =>
      have hx0 : x = [] := List.length_eq_zero_iff.mp h1
      subst hx0
      simp
    | cons b bs' =>
      cases x with
      | nil => simp at h1
      | cons a xs =>
        have h0 := h3 ⟨0, by simp⟩
        simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getD_cons_zero] at h0
        simp [Nat.lt_succ_iff, h0.2]

private lemma rowShapes_disjoint (bs : List (ℕ × ℕ)) (hbs : IsYoungInterval bs) :
    Set.PairwiseDisjoint (heights bs : Set ℕ) (rowShapes bs) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have h1 := ((mem_rowShapes_iff bs hbs j₁ x).1 hx₁).2.2.2
  have h2 := ((mem_rowShapes_iff bs hbs j₂ x).1 hx₂).2.2.2
  exact hne (h1.symm.trans h2)

private lemma rowLE_of_length_eq {bs : List (ℕ × ℕ)} {x y : List ℕ}
    (hx : x.length = bs.length) (hy : y.length = bs.length) :
    rowLE x y ↔ ∀ i : Fin bs.length, x.getD i.1 0 ≤ y.getD i.1 0 := by
  constructor
  · intro h i; exact h i.1
  · intro h i
    by_cases hi : i < bs.length
    · exact h ⟨i, hi⟩
    · have hi1 : x.length ≤ i := hx ▸ le_of_not_gt hi
      have hi2 : y.length ≤ i := hy ▸ le_of_not_gt hi
      simp [List.getD_eq_default, hi1, hi2]

private lemma getD_of_pairwise_ge {x : List ℕ} (hx : x.Pairwise (fun a b => b ≤ a))
    {i j : ℕ} (hij : i ≤ j) : x.getD j 0 ≤ x.getD i 0 := by
  induction x generalizing i j with
  | nil => simp
  | cons a xs ih =>
    rw [pairwise_ge_cons_iff] at hx
    cases j with
    | zero =>
      have hi0 : i = 0 := Nat.le_zero.mp hij
      subst hi0
      simp
    | succ j' =>
      cases i with
      | zero =>
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        by_cases hj' : j' < xs.length
        · clear ih hij
          induction xs generalizing j' with
          | nil => simp at hj'
          | cons q xs' ihxs =>
            rw [pairwise_ge_cons_iff] at hx
            cases j' with
            | zero => simpa using hx.1
            | succ j'' =>
              have hq : xs'.headD 0 ≤ q := hx.2.1
              have ih1 := ihxs ⟨hq.trans hx.1, hx.2.2⟩ j'' (Nat.succ_lt_succ_iff.mp hj')
              simpa using ih1
        · rw [List.getD_eq_default _ _ (le_of_not_gt hj')]
          exact Nat.zero_le _
      | succ i' =>
        simp only [List.getD_cons_succ]
        exact ih hx.2 (Nat.succ_le_succ_iff.mp hij)

private lemma removableCount_eq_sum : ∀ (bs : List (ℕ × ℕ)) (y : List ℕ),
    y.length = bs.length →
    removableCount bs y = ∑ i : Fin bs.length,
      if (bs[i]).1 < y.getD i.1 0 ∧ y.getD (i.1 + 1) 0 < y.getD i.1 0 then 1 else 0 := by
  intro bs
  induction bs with
  | nil =>
    intro y hy
    simp [removableCount]
  | cons b bs' ih =>
    rcases b with ⟨lo, hi⟩
    intro y hy
    cases y with
    | nil => simp at hy
    | cons j ys =>
      simp only [List.length_cons, Nat.succ_inj] at hy
      rw [removableCount, ih ys hy]
      symm
      dsimp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      cases ys <;> simp [List.getD_cons_zero, List.getD_cons_succ]

private lemma isHasseEdge_iff (bs : List (ℕ × ℕ)) (hbs : IsYoungInterval bs)
    {x y : List ℕ} (hx : x ∈ intervalRows bs) (hy : y ∈ intervalRows bs) :
    IsHasseEdge bs x y ↔
      ∃ i : Fin bs.length,
        y.getD i.1 0 = x.getD i.1 0 + 1 ∧
        ∀ j : Fin bs.length, j ≠ i → y.getD j.1 0 = x.getD j.1 0 := by
  obtain ⟨hx_len, hx_pw, hx_bnd⟩ := (mem_intervalRows_iff bs hbs x).1 hx
  obtain ⟨hy_len, hy_pw, hy_bnd⟩ := (mem_intervalRows_iff bs hbs y).1 hy
  constructor
  · rintro ⟨hne, hle, hcov⟩
    have h_ex : ∃ i : Fin bs.length, x.getD i.1 0 < y.getD i.1 0 := by
      by_contra hall
      push Not at hall
      apply hne
      apply List.ext_getElem (hx_len.trans hy_len.symm)
      intro i hi1 hi2
      have h1 := hle i
      have h2 := hall ⟨i, hx_len ▸ hi1⟩
      dsimp only at h2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1] at h1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] at h1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] at h2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1] at h2
      exact le_antisymm (by simpa using h1) (by simpa using h2)
    let S : Finset (Fin bs.length) := Finset.univ.filter fun i => x.getD i.1 0 < y.getD i.1 0
    have hS_ne : S.Nonempty := by
      obtain ⟨i, hi⟩ := h_ex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i := S.max' hS_ne
    have hi_mem : i ∈ S := Finset.max'_mem S hS_ne
    have hi_lt : x.getD i.1 0 < y.getD i.1 0 := (Finset.mem_filter.mp hi_mem).2
    have hi_max : ∀ j : Fin bs.length, i < j → y.getD j.1 0 = x.getD j.1 0 := by
      intro j hj
      have hj_not : j ∉ S := fun hjm => not_lt_of_ge (Finset.le_max' S j hjm) hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj_not
      exact le_antisymm hj_not (hle j.1)
    let z : List ℕ := List.ofFn fun t : Fin bs.length =>
      if t = i then y.getD t.1 0 - 1 else y.getD t.1 0
    have hz_len : z.length = bs.length := by simp [z]
    have hz_get : ∀ t : Fin bs.length,
        z.getD t.1 0 = if t = i then y.getD t.1 0 - 1 else y.getD t.1 0 := by
      intro t
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [t.2]
    have hz_pw : z.Pairwise (fun a b => b ≤ a) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha_z hb_z hab
      have ha : a < bs.length := hz_len ▸ ha_z
      have hb : b < bs.length := hz_len ▸ hb_z
      have hza : z[a] = z.getD a 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_z]; rfl
      have hzb : z[b] = z.getD b 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_z]; rfl
      rw [hza, hzb, hz_get ⟨a, ha⟩, hz_get ⟨b, hb⟩]
      dsimp only
      have hy_ab : y.getD b 0 ≤ y.getD a 0 := getD_of_pairwise_ge hy_pw hab.le
      split_ifs with h1 h2 h2
      · exfalso; exact hab.ne (congrArg Fin.val (h2.trans h1.symm))
      · omega
      · have hlt : i < ⟨b, hb⟩ := h2 ▸ (hab : (⟨a, ha⟩ : Fin bs.length) < ⟨b, hb⟩)
        have hbx : y.getD b 0 = x.getD b 0 := hi_max ⟨b, hb⟩ hlt
        have hxa : x.getD a 0 < y.getD a 0 := by
          have := hi_lt; rw [← h2] at this; exact this
        have hx_ab : x.getD b 0 ≤ x.getD a 0 := getD_of_pairwise_ge hx_pw hab.le
        omega
      · exact hy_ab
    have hz_bnd : ∀ t : Fin bs.length, (bs[t]).1 ≤ z.getD t.1 0 ∧ z.getD t.1 0 ≤ (bs[t]).2 := by
      intro t
      rw [hz_get t]
      split_ifs with ht
      · subst ht
        have h1 := (hx_bnd i).1
        have h2 := (hy_bnd i).2
        omega
      · exact hy_bnd t
    have hz_mem : z ∈ intervalRows bs := (mem_intervalRows_iff bs hbs z).2 ⟨hz_len, hz_pw, hz_bnd⟩
    have hxz : rowLE x z := by
      rw [rowLE_of_length_eq hx_len hz_len]
      intro t
      rw [hz_get t]
      split_ifs with ht
      · subst ht; omega
      · exact hle t.1
    have hzy : rowLE z y := by
      rw [rowLE_of_length_eq hz_len hy_len]
      intro t
      rw [hz_get t]
      split_ifs <;> omega
    have hcov_z := hcov z hz_mem hxz hzy
    have hzy_ne : z ≠ y := by
      intro h
      have := congrArg (fun l => l.getD i.1 0) h
      rw [hz_get i, if_pos rfl] at this
      omega
    have hzx : z = x := hcov_z.resolve_right hzy_ne
    refine ⟨i, ?_, ?_⟩
    · have := congrArg (fun l => l.getD i.1 0) hzx
      rw [hz_get i, if_pos rfl] at this
      omega
    · intro j hj
      have := congrArg (fun l => l.getD j.1 0) hzx
      rw [hz_get j, if_neg hj] at this
      exact this
  · rintro ⟨i, hi_eq, hj_eq⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hxy
      have := congrArg (fun l => l.getD i.1 0) hxy
      omega
    · rw [rowLE_of_length_eq hx_len hy_len]
      intro j
      by_cases hji : j = i
      · subst hji; omega
      · rw [hj_eq j hji]
    · intro z hz hxz hzy
      obtain ⟨hz_len, -, -⟩ := (mem_intervalRows_iff bs hbs z).1 hz
      have hzx_or : z.getD i.1 0 = x.getD i.1 0 ∨ z.getD i.1 0 = y.getD i.1 0 := by
        have h1 := hxz i.1
        have h2 := hzy i.1
        omega
      rcases hzx_or with hzi | hzi
      · left
        apply List.ext_getElem (hz_len.trans hx_len.symm)
        intro t ht1 ht2
        have h1 := hxz t
        have h2 := hzy t
        have hval : z.getD t 0 = x.getD t 0 := by
          by_cases hti : (⟨t, hz_len ▸ ht1⟩ : Fin bs.length) = i
          · cases hti; exact hzi
          · have := hj_eq ⟨t, hz_len ▸ ht1⟩ hti
            dsimp only at this; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1] at hval
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2] at hval
        simpa using hval
      · right
        apply List.ext_getElem (hz_len.trans hy_len.symm)
        intro t ht1 ht2
        have h1 := hxz t
        have h2 := hzy t
        have hval : z.getD t 0 = y.getD t 0 := by
          by_cases hti : (⟨t, hz_len ▸ ht1⟩ : Fin bs.length) = i
          · cases hti; exact hzi
          · have := hj_eq ⟨t, hz_len ▸ ht1⟩ hti
            dsimp only at this; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1] at hval
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2] at hval
        simpa using hval

private lemma edgeCount_eq_sum_removable (bs : List (ℕ × ℕ)) (hbs : IsYoungInterval bs) :
    edgeCount bs = ∑ y ∈ intervalRows bs, removableCount bs y := by
  classical
  unfold edgeCount
  rw [Finset.card_filter]
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨hy_len, hy_pw, hy_bnd⟩ := (mem_intervalRows_iff bs hbs y).1 hy
  rw [removableCount_eq_sum bs y hy_len]
  have h_sum_x : (∑ x ∈ intervalRows bs, if IsHasseEdge bs x y then 1 else 0) =
      ((intervalRows bs).filter (fun x => IsHasseEdge bs x y)).card := by
    rw [Finset.card_filter]
  rw [h_sum_x]
  have h_sum_i : (∑ i : Fin bs.length,
      if (bs[i]).1 < y.getD i.1 0 ∧ y.getD (i.1 + 1) 0 < y.getD i.1 0 then 1 else 0) =
      (Finset.univ.filter fun i : Fin bs.length =>
        (bs[i]).1 < y.getD i.1 0 ∧ y.getD (i.1 + 1) 0 < y.getD i.1 0).card := by
    rw [Finset.card_filter]
  rw [h_sum_i]
  refine Finset.card_bij
    (fun x hx => Classical.choose ((isHasseEdge_iff bs hbs (Finset.mem_filter.mp hx).1 hy).1
      (Finset.mem_filter.mp hx).2))
    ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    obtain ⟨hx_mem, hx_edge⟩ := hx
    set i := Classical.choose ((isHasseEdge_iff bs hbs hx_mem hy).1 hx_edge)
    have hi := Classical.choose_spec ((isHasseEdge_iff bs hbs hx_mem hy).1 hx_edge)
    have hi_1 : y.getD i.1 0 = x.getD i.1 0 + 1 := hi.1
    have hi_2 : ∀ j : Fin bs.length, j ≠ i → y.getD j.1 0 = x.getD j.1 0 := hi.2
    obtain ⟨hx_len, hx_pw, hx_bnd⟩ := (mem_intervalRows_iff bs hbs x).1 hx_mem
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have := (hx_bnd i).1
      omega
    · by_cases hi1 : i.1 + 1 < bs.length
      · have hne : (⟨i.1 + 1, hi1⟩ : Fin bs.length) ≠ i := Fin.ne_of_val_ne (by dsimp; omega)
        have heq := hi_2 ⟨i.1 + 1, hi1⟩ hne
        dsimp only at heq
        have hle : x.getD (i.1 + 1) 0 ≤ x.getD i.1 0 := getD_of_pairwise_ge hx_pw (Nat.le_succ _)
        omega
      · have hzero : y.getD (i.1 + 1) 0 = 0 := List.getD_eq_default _ _ (by rw [hy_len]; omega)
        omega
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter] at hx₁ hx₂
    set i₁ := Classical.choose ((isHasseEdge_iff bs hbs hx₁.1 hy).1 hx₁.2)
    have hi₁ := Classical.choose_spec ((isHasseEdge_iff bs hbs hx₁.1 hy).1 hx₁.2)
    set i₂ := Classical.choose ((isHasseEdge_iff bs hbs hx₂.1 hy).1 hx₂.2)
    have hi₂ := Classical.choose_spec ((isHasseEdge_iff bs hbs hx₂.1 hy).1 hx₂.2)
    have hi₁_1 : y.getD i₁.1 0 = x₁.getD i₁.1 0 + 1 := hi₁.1
    have hi₁_2 : ∀ j : Fin bs.length, j ≠ i₁ → y.getD j.1 0 = x₁.getD j.1 0 := hi₁.2
    have hi₂_1 : y.getD i₁.1 0 = x₂.getD i₁.1 0 + 1 := heq ▸ hi₂.1
    have hi₂_2 : ∀ j : Fin bs.length, j ≠ i₁ → y.getD j.1 0 = x₂.getD j.1 0 := heq ▸ hi₂.2
    obtain ⟨hx₁_len, -, -⟩ := (mem_intervalRows_iff bs hbs x₁).1 hx₁.1
    obtain ⟨hx₂_len, -, -⟩ := (mem_intervalRows_iff bs hbs x₂).1 hx₂.1
    apply List.ext_getElem (hx₁_len.trans hx₂_len.symm)
    intro t ht1 ht2
    have hval : x₁.getD t 0 = x₂.getD t 0 := by
      by_cases hti : (⟨t, hx₁_len ▸ ht1⟩ : Fin bs.length) = i₁
      · have htv : t = i₁.1 := congrArg Fin.val hti
        rw [htv]; omega
      · have h1 := hi₁_2 ⟨t, hx₁_len ▸ ht1⟩ hti
        have h2 := hi₂_2 ⟨t, hx₁_len ▸ ht1⟩ hti
        dsimp only at h1 h2
        omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2] at hval
    simpa using hval
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    let x : List ℕ := List.ofFn fun t : Fin bs.length =>
      if t = i then y.getD t.1 0 - 1 else y.getD t.1 0
    have hx_len : x.length = bs.length := by simp [x]
    have hx_get : ∀ t : Fin bs.length,
        x.getD t.1 0 = if t = i then y.getD t.1 0 - 1 else y.getD t.1 0 := by
      intro t
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [t.2]
    have hx_pw : x.Pairwise (fun a b => b ≤ a) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha_x hb_x hab
      have ha : a < bs.length := hx_len ▸ ha_x
      have hb : b < bs.length := hx_len ▸ hb_x
      have hxa : x[a] = x.getD a 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_x]; rfl
      have hxb : x[b] = x.getD b 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_x]; rfl
      rw [hxa, hxb, hx_get ⟨a, ha⟩, hx_get ⟨b, hb⟩]
      dsimp only
      have hy_ab : y.getD b 0 ≤ y.getD a 0 := getD_of_pairwise_ge hy_pw hab.le
      split_ifs with h1 h2 h2
      · exfalso; exact hab.ne (congrArg Fin.val (h2.trans h1.symm))
      · omega
      · have h_ai : i.1 + 1 ≤ b := by
          have := congrArg Fin.val h2; dsimp at this; omega
        have hy_next : y.getD b 0 ≤ y.getD (i.1 + 1) 0 := getD_of_pairwise_ge hy_pw h_ai
        have hya : y.getD a 0 = y.getD i.1 0 := by
          have := congrArg Fin.val h2; dsimp at this; rw [this]
        omega
      · exact hy_ab
    have hx_bnd : ∀ t : Fin bs.length, (bs[t]).1 ≤ x.getD t.1 0 ∧ x.getD t.1 0 ≤ (bs[t]).2 := by
      intro t
      rw [hx_get t]
      split_ifs with ht
      · rw [ht]; have := (hy_bnd i).2; omega
      · exact hy_bnd t
    have hx_mem : x ∈ intervalRows bs := (mem_intervalRows_iff bs hbs x).2 ⟨hx_len, hx_pw, hx_bnd⟩
    have hx_edge : IsHasseEdge bs x y := by
      rw [isHasseEdge_iff bs hbs hx_mem hy]
      refine ⟨i, ?_, ?_⟩
      · rw [hx_get i, if_pos rfl]; omega
      · intro j hj; rw [hx_get j, if_neg hj]
    refine ⟨x, Finset.mem_filter.mpr ⟨hx_mem, hx_edge⟩, ?_⟩
    set i' := Classical.choose ((isHasseEdge_iff bs hbs hx_mem hy).1 hx_edge)
    have hi' := Classical.choose_spec ((isHasseEdge_iff bs hbs hx_mem hy).1 hx_edge)
    by_contra hne
    have hval := hi'.2 i (Ne.symm hne)
    rw [hx_get i, if_pos rfl] at hval
    omega

private lemma rowDP_spec : ∀ (bs : List (ℕ × ℕ)), IsYoungInterval bs →
    ∀ j : ℕ,
      (rowDP bs j).1 = (rowShapes bs j).card ∧
      (rowDP bs j).2 = ∑ y ∈ rowShapes bs j, removableCount bs y := by
  intro bs hbs
  induction bs with
  | nil =>
    intro j
    by_cases hj : j = 0
    · subst hj; simp [rowDP, rowShapes, removableCount]
    · simp [rowDP, rowShapes, hj]
  | cons b bs' ih =>
    rcases b with ⟨lo, hi⟩
    have hbs' : IsYoungInterval bs' :=
      ⟨(List.pairwise_cons.mp hbs.1).2, (List.pairwise_cons.mp hbs.2.1).2,
        fun p hp => hbs.2.2 p (List.mem_cons_of_mem _ hp)⟩
    intro j
    by_cases hj : lo ≤ j ∧ j ≤ hi
    · simp only [rowDP, rowShapes, if_pos hj]
      have h_disj : Set.PairwiseDisjoint (Finset.range (j + 1) : Set ℕ)
          (fun q => (rowShapes bs' q).image (List.cons j)) := by
        intro q₁ _ q₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_image] at hx₁ hx₂
        obtain ⟨y₁, hy₁, rfl⟩ := hx₁
        obtain ⟨y₂, hy₂, heq⟩ := hx₂
        have hy_eq : y₁ = y₂ := (List.cons.inj heq).2.symm
        subst hy_eq
        have hq1 := ((mem_rowShapes_iff bs' hbs' q₁ y₁).1 hy₁).2.2.2
        have hq2 := ((mem_rowShapes_iff bs' hbs' q₂ y₁).1 hy₂).2.2.2
        exact hne (hq1.symm.trans hq2)
      rw [Finset.card_biUnion h_disj, Finset.sum_biUnion h_disj]
      constructor
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.card_image_of_injective _ (List.cons_injective), (ih hbs' q).1]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_image (fun a _ b _ h => List.cons_injective h)]
        have h_rem : ∀ y ∈ rowShapes bs' q,
            removableCount ((lo, hi) :: bs') (j :: y) =
              removableCount bs' y + if lo < j ∧ q < j then 1 else 0 := by
          intro y hy
          have hhead := ((mem_rowShapes_iff bs' hbs' q y).1 hy).2.2.2
          rw [List.headD_eq_head?_getD] at hhead
          simp [removableCount, hhead, add_comm]
        rw [Finset.sum_congr rfl h_rem, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        rw [(ih hbs' q).1, (ih hbs' q).2]
        split_ifs <;> simp
    · simp [rowDP, rowShapes, hj]

private lemma pairwise_getD_iff {α : Type*} (r : α → α → Prop) (l : List α) (d : α) :
    l.Pairwise r ↔ ∀ a b : Fin l.length, a < b → r (l.getD a.1 d) (l.getD b.1 d) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h a b hab
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a.2,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b.2]
    exact h a.1 b.1 a.2 b.2 hab
  · intro h i j hi hj hij
    have h1 := h ⟨i, hi⟩ ⟨j, hj⟩ hij
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h1
    exact h1

private lemma getD_antitone_fst {bs : List (ℕ × ℕ)} (hbs : IsYoungInterval bs)
    {a b : ℕ} (ha : a ≤ b) (hb : b < bs.length) :
    (bs.getD b (0, 0)).1 ≤ (bs.getD a (0, 0)).1 := by
  have hpw := (List.pairwise_iff_getElem.mp hbs.1)
  have ha' : a < bs.length := ha.trans_lt hb
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha']
  rcases eq_or_lt_of_le ha with rfl | hlt
  · simp
  · have hle := hpw a b (by simp [ha']) (by simp [hb]) hlt
    simp only [List.getElem_map] at hle
    exact hle

private lemma getD_antitone_snd {bs : List (ℕ × ℕ)} (hbs : IsYoungInterval bs)
    {a b : ℕ} (ha : a ≤ b) (hb : b < bs.length) :
    (bs.getD b (0, 0)).2 ≤ (bs.getD a (0, 0)).2 := by
  have hpw := (List.pairwise_iff_getElem.mp hbs.2.1)
  have ha' : a < bs.length := ha.trans_lt hb
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha']
  rcases eq_or_lt_of_le ha with rfl | hlt
  · simp
  · have hle := hpw a b (by simp [ha']) (by simp [hb]) hlt
    simp only [List.getElem_map] at hle
    exact hle

private lemma shiftBounds_isYoungInterval (bs : List (ℕ × ℕ)) (hbs : IsYoungInterval bs)
    (i : Fin bs.length) (hi : (bs.getD i.1 (0, 0)).1 < (bs.getD i.1 (0, 0)).2) :
    IsYoungInterval (shiftBounds bs i.1) := by
  have hget : ∀ t : Fin bs.length,
      (shiftBounds bs i.1).getD t.1 (0, 0) =
        shiftBound (bs.getD i.1 (0, 0)) i.1 t.1 (bs.getD t.1 (0, 0)) := by
    intro t
    simp [shiftBounds, List.getD_eq_getElem?_getD, List.getElem?_ofFn, t.2]
  have hlen : (shiftBounds bs i.1).length = bs.length := by simp [shiftBounds]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_map, hlen] at ha hb
    have ha' : ((shiftBounds bs i.1).map Prod.fst)[a]'(by simp [hlen, ha]) =
        ((shiftBounds bs i.1).getD a (0, 0)).1 := by
      rw [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hb' : ((shiftBounds bs i.1).map Prod.fst)[b]'(by simp [hlen, hb]) =
        ((shiftBounds bs i.1).getD b (0, 0)).1 := by
      rw [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [ha', hb', hget ⟨a, ha⟩, hget ⟨b, hb⟩]
    simp only [shiftBound]
    have h_ab := getD_antitone_fst hbs hab.le hb
    split_ifs with h1 h2 h2
    · exact max_le_max_left _ (Nat.sub_le_sub_right h_ab 1)
    · exfalso; omega
    · have hbi := getD_antitone_fst hbs (Nat.lt_of_not_ge h1).le hb
      exact hbi.trans (le_max_left _ _)
    · exact h_ab
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_map, hlen] at ha hb
    have ha' : ((shiftBounds bs i.1).map Prod.snd)[a]'(by simp [hlen, ha]) =
        ((shiftBounds bs i.1).getD a (0, 0)).2 := by
      rw [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hb' : ((shiftBounds bs i.1).map Prod.snd)[b]'(by simp [hlen, hb]) =
        ((shiftBounds bs i.1).getD b (0, 0)).2 := by
      rw [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [ha', hb', hget ⟨a, ha⟩, hget ⟨b, hb⟩]
    simp only [shiftBound]
    have h_ab := getD_antitone_snd hbs hab.le hb
    split_ifs with h1 h2 h2
    · exact Nat.sub_le_sub_right h_ab 1
    · exfalso; omega
    · have hia := getD_antitone_snd hbs h2 i.2
      exact (min_le_left _ _).trans (Nat.sub_le_sub_right hia 1)
    · exact min_le_min_left _ h_ab
  · intro p hp
    simp only [shiftBounds, List.mem_ofFn] at hp
    obtain ⟨t, rfl⟩ := hp
    simp only [shiftBound]
    have ht_le : (bs.getD t.1 (0, 0)).1 ≤ (bs.getD t.1 (0, 0)).2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.2]
      exact hbs.2.2 _ (List.getElem_mem t.2)
    split_ifs with ht
    · have hit := getD_antitone_snd hbs ht i.2
      omega
    · have hti := getD_antitone_fst hbs (Nat.lt_of_not_ge ht).le t.2
      omega

private lemma sum_removable_eq_sum_shiftBounds (bs : List (ℕ × ℕ)) (hbs : IsYoungInterval bs) :
    ∑ y ∈ intervalRows bs, removableCount bs y =
      ∑ i ∈ (Finset.range bs.length).filter
          (fun i => (bs.getD i (0, 0)).1 < (bs.getD i (0, 0)).2),
        (intervalRows (shiftBounds bs i)).card := by
  have h_sum1 : ∑ y ∈ intervalRows bs, removableCount bs y =
      ∑ i : Fin bs.length, ∑ y ∈ intervalRows bs,
        if (bs[i]).1 < y.getD i.1 0 ∧ y.getD (i.1 + 1) 0 < y.getD i.1 0 then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    exact removableCount_eq_sum bs y ((mem_intervalRows_iff bs hbs y).1 hy).1
  rw [h_sum1]
  have h_filt : ∑ i ∈ (Finset.range bs.length).filter
      (fun i => (bs.getD i (0, 0)).1 < (bs.getD i (0, 0)).2),
      (intervalRows (shiftBounds bs i)).card =
      ∑ i : Fin bs.length,
        if (bs.getD i.1 (0, 0)).1 < (bs.getD i.1 (0, 0)).2 then
          (intervalRows (shiftBounds bs i.1)).card else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i hi => ⟨i, by simp only [Finset.mem_filter, Finset.mem_range] at hi; exact hi.1⟩) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hi ⊢
      exact hi.2
    · intro i₁ _ i₂ _ h; exact congrArg Fin.val h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, ?_⟩, rfl⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2] using hi
    · intro i _; rfl
  rw [h_filt]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h_lhs_card : (∑ y ∈ intervalRows bs,
      if (bs[i]).1 < y.getD i.1 0 ∧ y.getD (i.1 + 1) 0 < y.getD i.1 0 then 1 else 0) =
      ((intervalRows bs).filter fun y =>
        (bs[i]).1 < y.getD i.1 0 ∧ y.getD (i.1 + 1) 0 < y.getD i.1 0).card := by
    rw [Finset.card_filter]
  rw [h_lhs_card]
  by_cases hi : (bs.getD i.1 (0, 0)).1 < (bs.getD i.1 (0, 0)).2
  · rw [if_pos hi]
    have hbs' := shiftBounds_isYoungInterval bs hbs i hi
    have hshift_len : (shiftBounds bs i.1).length = bs.length := by simp [shiftBounds]
    have hshift_get : ∀ t : Fin bs.length,
        ((shiftBounds bs i.1)[t.1]'(by omega)) =
          shiftBound (bs.getD i.1 (0, 0)) i.1 t.1 (bs.getD t.1 (0, 0)) := by
      intro t
      simp [shiftBounds]
    refine Finset.card_bij
      (fun y _ => List.ofFn fun t : Fin bs.length =>
        if t.1 ≤ i.1 then y.getD t.1 0 - 1 else y.getD t.1 0)
      ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter] at hy
      obtain ⟨hy_mem, hy_lo, hy_next⟩ := hy
      obtain ⟨hy_len, hy_pw, hy_bnd⟩ := (mem_intervalRows_iff bs hbs y).1 hy_mem
      rw [mem_intervalRows_iff _ hbs']
      let z : List ℕ := List.ofFn fun t : Fin bs.length =>
        if t.1 ≤ i.1 then y.getD t.1 0 - 1 else y.getD t.1 0
      have hz_len : z.length = bs.length := by simp [z]
      have hz_get : ∀ t : Fin bs.length,
          z.getD t.1 0 = if t.1 ≤ i.1 then y.getD t.1 0 - 1 else y.getD t.1 0 := by
        intro t; rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [t.2]
      refine ⟨hz_len.trans hshift_len.symm, ?_, ?_⟩
      · rw [List.pairwise_iff_getElem]
        intro a b ha_z hb_z hab
        have ha : a < bs.length := hz_len ▸ ha_z
        have hb : b < bs.length := hz_len ▸ hb_z
        have hza : z[a] = z.getD a 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_z]; rfl
        have hzb : z[b] = z.getD b 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_z]; rfl
        rw [hza, hzb, hz_get ⟨a, ha⟩, hz_get ⟨b, hb⟩]
        dsimp only
        have hy_ab := getD_of_pairwise_ge hy_pw hab.le
        split_ifs with h1 h2 h2
        · omega
        · exfalso; omega
        · have hy_next' : y.getD b 0 ≤ y.getD (i.1 + 1) 0 :=
            getD_of_pairwise_ge hy_pw (Nat.succ_le_of_lt (Nat.lt_of_not_ge h1))
          have hy_ai : y.getD i.1 0 ≤ y.getD a 0 := getD_of_pairwise_ge hy_pw h2
          omega
        · exact hy_ab
      · intro t'
        let t : Fin bs.length := ⟨t'.1, by omega⟩
        have h_eq1 : ((shiftBounds bs i.1)[t']).1 =
            (shiftBound (bs.getD i.1 (0, 0)) i.1 t.1 (bs.getD t.1 (0, 0))).1 := by
          simpa [Fin.getElem_fin, t] using congrArg Prod.fst (hshift_get t)
        have h_eq2 : ((shiftBounds bs i.1)[t']).2 =
            (shiftBound (bs.getD i.1 (0, 0)) i.1 t.1 (bs.getD t.1 (0, 0))).2 := by
          simpa [Fin.getElem_fin, t] using congrArg Prod.snd (hshift_get t)
        rw [h_eq1, h_eq2, hz_get t]
        simp only [shiftBound]
        have hyt := hy_bnd t
        have hbst : bs.getD t.1 (0, 0) = bs[t] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, t.2]
        have hbsi : bs.getD i.1 (0, 0) = bs[i] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, i.2]
        rw [hbst, hbsi]
        split_ifs with ht
        · have hyi : y.getD i.1 0 ≤ y.getD t.1 0 := getD_of_pairwise_ge hy_pw ht
          omega
        · have hti : y.getD t.1 0 ≤ y.getD (i.1 + 1) 0 :=
            getD_of_pairwise_ge hy_pw (Nat.succ_le_of_lt (Nat.lt_of_not_ge ht))
          have hyi2 : y.getD i.1 0 ≤ (bs[i]).2 := (hy_bnd i).2
          omega
    · intro y₁ hy₁ y₂ hy₂ heq
      simp only [Finset.mem_filter] at hy₁ hy₂
      obtain ⟨hy₁_len, hy₁_pw, hy₁_bnd⟩ := (mem_intervalRows_iff bs hbs y₁).1 hy₁.1
      obtain ⟨hy₂_len, hy₂_pw, hy₂_bnd⟩ := (mem_intervalRows_iff bs hbs y₂).1 hy₂.1
      apply List.ext_getElem (hy₁_len.trans hy₂_len.symm)
      intro t ht1 ht2
      have h_ofFn := congrArg (fun l => l.getD t 0) heq
      have ht_bs : t < bs.length := hy₁_len ▸ ht1
      have h_lhs : (List.ofFn fun s : Fin bs.length =>
          if s.1 ≤ i.1 then y₁.getD s.1 0 - 1 else y₁.getD s.1 0).getD t 0 =
          if t ≤ i.1 then y₁.getD t 0 - 1 else y₁.getD t 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos ht_bs]
        rfl
      have h_rhs : (List.ofFn fun s : Fin bs.length =>
          if s.1 ≤ i.1 then y₂.getD s.1 0 - 1 else y₂.getD s.1 0).getD t 0 =
          if t ≤ i.1 then y₂.getD t 0 - 1 else y₂.getD t 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos ht_bs]
        rfl
      rw [h_lhs, h_rhs] at h_ofFn
      have h1_pos : ∀ s : Fin bs.length, s.1 ≤ i.1 → 0 < y₁.getD s.1 0 := by
        intro s hs
        have := getD_of_pairwise_ge hy₁_pw hs
        omega
      have h2_pos : ∀ s : Fin bs.length, s.1 ≤ i.1 → 0 < y₂.getD s.1 0 := by
        intro s hs
        have := getD_of_pairwise_ge hy₂_pw hs
        omega
      have hval : y₁.getD t 0 = y₂.getD t 0 := by
        split_ifs at h_ofFn with hti
        · have hp1 := h1_pos ⟨t, ht_bs⟩ hti
          have hp2 := h2_pos ⟨t, ht_bs⟩ hti
          dsimp only at hp1 hp2
          omega
        · exact h_ofFn
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2] at hval
      simpa using hval
    · intro z hz
      obtain ⟨hz_len, hz_pw, hz_bnd⟩ := (mem_intervalRows_iff _ hbs' z).1 hz
      let y : List ℕ := List.ofFn fun t : Fin bs.length =>
        if t.1 ≤ i.1 then z.getD t.1 0 + 1 else z.getD t.1 0
      have hy_len : y.length = bs.length := by simp [y]
      have hy_get : ∀ t : Fin bs.length,
          y.getD t.1 0 = if t.1 ≤ i.1 then z.getD t.1 0 + 1 else z.getD t.1 0 := by
        intro t; rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [t.2]
      have hy_pw : y.Pairwise (fun a b => b ≤ a) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha_y hb_y hab
        have ha : a < bs.length := hy_len ▸ ha_y
        have hb : b < bs.length := hy_len ▸ hb_y
        have hya : y[a] = y.getD a 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_y]; rfl
        have hyb : y[b] = y.getD b 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_y]; rfl
        rw [hya, hyb, hy_get ⟨a, ha⟩, hy_get ⟨b, hb⟩]
        have hz_ab := getD_of_pairwise_ge hz_pw hab.le
        split_ifs with h1 h2 h2
        · dsimp only at *; omega
        · exfalso; dsimp only at *; omega
        · dsimp only at *; omega
        · exact hz_ab
      have hy_bnd : ∀ t : Fin bs.length, (bs[t]).1 ≤ y.getD t.1 0 ∧ y.getD t.1 0 ≤ (bs[t]).2 := by
        intro t
        have hzt := hz_bnd ⟨t.1, by omega⟩
        simp only [Fin.getElem_fin] at hzt
        have h_eq1 : ((shiftBounds bs i.1)[t.1]'(by omega)).1 =
            (shiftBound (bs.getD i.1 (0, 0)) i.1 t.1 (bs.getD t.1 (0, 0))).1 := by
          simpa using congrArg Prod.fst (hshift_get t)
        have h_eq2 : ((shiftBounds bs i.1)[t.1]'(by omega)).2 =
            (shiftBound (bs.getD i.1 (0, 0)) i.1 t.1 (bs.getD t.1 (0, 0))).2 := by
          simpa using congrArg Prod.snd (hshift_get t)
        rw [h_eq1, h_eq2] at hzt
        simp only [shiftBound] at hzt
        have hbst : bs.getD t.1 (0, 0) = bs[t] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, t.2]
        rw [hbst] at hzt
        rw [hy_get t]
        split_ifs at hzt ⊢ with ht
        · have h_pos : 0 < (bs[t]).2 := by
            have := getD_antitone_snd hbs ht i.2
            rw [hbst] at this
            omega
          omega
        · omega
      have hy_mem : y ∈ intervalRows bs := (mem_intervalRows_iff bs hbs y).2 ⟨hy_len, hy_pw, hy_bnd⟩
      have hy_lo : (bs[i]).1 < y.getD i.1 0 := by
        have hzi := hz_bnd ⟨i.1, by omega⟩
        simp only [Fin.getElem_fin] at hzi
        have h_eq1 : ((shiftBounds bs i.1)[i.1]'(by omega)).1 =
            (shiftBound (bs.getD i.1 (0, 0)) i.1 i.1 (bs.getD i.1 (0, 0))).1 := by
          simpa using congrArg Prod.fst (hshift_get i)
        rw [h_eq1] at hzi
        simp only [shiftBound, le_refl, ↓reduceIte] at hzi
        have hbsi : bs.getD i.1 (0, 0) = bs[i] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, i.2]
        rw [hbsi] at hzi
        rw [hy_get i, if_pos (le_refl _)]
        omega
      have hy_next : y.getD (i.1 + 1) 0 < y.getD i.1 0 := by
        by_cases hi1 : i.1 + 1 < bs.length
        · have hzi1 := hz_bnd ⟨i.1 + 1, by omega⟩
          simp only [Fin.getElem_fin] at hzi1
          have h_eq2 : ((shiftBounds bs i.1)[i.1 + 1]'(by omega)).2 =
              (shiftBound (bs.getD i.1 (0, 0)) i.1 (i.1 + 1) (bs.getD (i.1 + 1) (0, 0))).2 := by
            simpa using congrArg Prod.snd (hshift_get ⟨i.1 + 1, hi1⟩)
          rw [h_eq2] at hzi1
          simp only [shiftBound, show ¬ (i.1 + 1 ≤ i.1) by omega, ↓reduceIte] at hzi1
          have hzi := hz_bnd ⟨i.1, by omega⟩
          simp only [Fin.getElem_fin] at hzi
          have h_eq1 : ((shiftBounds bs i.1)[i.1]'(by omega)).1 =
              (shiftBound (bs.getD i.1 (0, 0)) i.1 i.1 (bs.getD i.1 (0, 0))).1 := by
            simpa using congrArg Prod.fst (hshift_get i)
          rw [h_eq1] at hzi
          simp only [shiftBound, le_refl, ↓reduceIte] at hzi
          have hbsi : bs.getD i.1 (0, 0) = bs[i] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, i.2]
          rw [hbsi] at hzi hzi1
          have hz_le : z.getD (i.1 + 1) 0 ≤ z.getD i.1 0 := getD_of_pairwise_ge hz_pw (Nat.le_succ _)
          rw [hy_get ⟨i.1 + 1, hi1⟩, hy_get i]
          dsimp only
          rw [if_neg (by omega), if_pos (le_refl _)]
          omega
        · rw [List.getD_eq_default _ _ (by rw [hy_len]; omega), hy_get i, if_pos (le_refl _)]
          omega
      refine ⟨y, Finset.mem_filter.mpr ⟨hy_mem, hy_lo, hy_next⟩, ?_⟩
      apply List.ext_getElem (by simp [hz_len, hshift_len])
      intro t ht1 ht2
      have ht_bs : t < bs.length := by simpa using ht1
      have h_val : (List.ofFn fun t : Fin bs.length =>
          if t.1 ≤ i.1 then y.getD t.1 0 - 1 else y.getD t.1 0).getD t 0 = z.getD t 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos ht_bs]
        simp only [Option.getD_some, hy_get ⟨t, ht_bs⟩]
        split_ifs <;> omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2] at h_val
      simpa using h_val
  · rw [if_neg hi, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy
    rintro ⟨hy_lo, -⟩
    have hy_bnd := ((mem_intervalRows_iff bs hbs y).1 hy).2.2 i
    have hbsi : bs.getD i.1 (0, 0) = bs[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, i.2]
    rw [hbsi] at hi
    omega

private lemma krewerasMatrix_det_nil : (krewerasMatrix []).det = 1 := by
  have : IsEmpty (Fin ([] : List (ℕ × ℕ)).length) := ⟨fun x => Nat.not_lt_zero _ x.2⟩
  exact Matrix.det_isEmpty

private lemma krewerasMatrix_det_cons (b : ℕ × ℕ) (bs' : List (ℕ × ℕ)) :
    (krewerasMatrix (b :: bs')).det =
      ∑ i : Fin (bs'.length + 1),
        (-1 : ℤ) ^ i.1 *
          ((((b :: bs')[i]).2 + 1 - b.1).choose (i.1 + 1) : ℤ) *
          (krewerasMatrix ((b :: bs').drop (i.1 + 1))).det := by
  let K := krewerasMatrix (b :: bs')
  have h0 := Matrix.det_succ_column_zero K
  change K.det = _
  rw [h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hK0 : K i 0 = ((((b :: bs')[i]).2 + 1 - b.1).choose (i.1 + 1) : ℤ) := by
    simp [K, krewerasMatrix]
  rw [hK0]
  congr 1
  let e : Fin i.1 ⊕ Fin (bs'.length - i.1) ≃ Fin bs'.length :=
    finSumFinEquiv.trans (finCongr (by omega))
  have hre : (K.submatrix i.succAbove Fin.succ).det =
      ((K.submatrix i.succAbove Fin.succ).reindex e.symm e.symm).det :=
    (Matrix.det_reindex_self e.symm _).symm
  rw [hre]
  let A : Matrix (Fin i.1) (Fin i.1) ℤ := fun r c =>
    (K.submatrix i.succAbove Fin.succ) (e (Sum.inl r)) (e (Sum.inl c))
  let B : Matrix (Fin i.1) (Fin (bs'.length - i.1)) ℤ := 0
  let C : Matrix (Fin (bs'.length - i.1)) (Fin i.1) ℤ := fun r c =>
    (K.submatrix i.succAbove Fin.succ) (e (Sum.inr r)) (e (Sum.inl c))
  let D : Matrix (Fin (bs'.length - i.1)) (Fin (bs'.length - i.1)) ℤ := fun r c =>
    (K.submatrix i.succAbove Fin.succ) (e (Sum.inr r)) (e (Sum.inr c))
  have hblocks : (K.submatrix i.succAbove Fin.succ).reindex e.symm e.symm =
      Matrix.fromBlocks A B C D := by
    ext r c
    rcases r with r | r <;> rcases c with c | c
    · rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₁]
    · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₂, B, Matrix.zero_apply]
      have her : (e (Sum.inl r)).1 = r.1 := by simp [e]
      have hec : (e (Sum.inr c)).1 = i.1 + c.1 := by simp [e]
      have hsucc1 : (i.succAbove (e (Sum.inl r))).1 = r.1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by rw [her]; exact r.2))]
        simpa using her
      have hsucc2 : (Fin.succ (e (Sum.inr c))).1 = i.1 + c.1 + 1 := by
        simp [hec]
      dsimp only [K, krewerasMatrix]
      rw [hsucc1, hsucc2, if_neg (by have := r.2; omega)]
    · rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₂₁]
    · rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₂₂]
  rw [hblocks, Matrix.det_fromBlocks_zero₁₂]
  have hA_tri : A.IsLowerTriangular := by
    intro r c hrc
    have her : (e (Sum.inl r)).1 = r.1 := by simp [e]
    have hec : (e (Sum.inl c)).1 = c.1 := by simp [e]
    have hsucc1 : (i.succAbove (e (Sum.inl r))).1 = r.1 := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by rw [her]; exact r.2))]
      simpa using her
    have hsucc2 : (Fin.succ (e (Sum.inl c))).1 = c.1 + 1 := by simp [hec]
    simp only [A, Matrix.submatrix_apply, K, krewerasMatrix, hsucc1, hsucc2]
    split_ifs with hle
    · exfalso; exact not_lt_of_ge hle (Nat.succ_lt_succ hrc)
    · rfl
  have hA_det : A.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular A hA_tri]
    refine Finset.prod_eq_one fun r _ => ?_
    have her : (e (Sum.inl r)).1 = r.1 := by simp [e]
    have hsucc1 : (i.succAbove (e (Sum.inl r))).1 = r.1 := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by rw [her]; exact r.2))]
      simpa using her
    have hsucc2 : (Fin.succ (e (Sum.inl r))).1 = r.1 + 1 := by simp [her]
    dsimp only [A, Matrix.submatrix_apply, K, krewerasMatrix]
    simp only [List.get_eq_getElem, hsucc1, hsucc2]
    simp
  rw [hA_det, one_mul]
  let e' : Fin (bs'.length - i.1) ≃ Fin ((b :: bs').drop (i.1 + 1)).length :=
    finCongr (by simp)
  rw [← Matrix.det_reindex_self e' D]
  congr 1
  ext r c
  have her : (e (Sum.inr (e'.symm r))).1 = i.1 + r.1 := by simp [e, e']
  have hec : (e (Sum.inr (e'.symm c))).1 = i.1 + c.1 := by simp [e, e']
  have hsucc1 : (i.succAbove (e (Sum.inr (e'.symm r)))).1 = i.1 + 1 + r.1 := by
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (by rw [her]; omega))]
    simp [her]; omega
  have hsucc2 : (Fin.succ (e (Sum.inr (e'.symm c)))).1 = i.1 + 1 + c.1 := by
    simp [hec]; omega
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  dsimp only [D, Matrix.submatrix_apply, K, krewerasMatrix]
  simp only [List.get_eq_getElem, hsucc1, hsucc2]
  split_ifs with h1 h2 h2
  · simp only [List.getElem_drop]
    congr 2 <;> omega
  all_goals first | exfalso; omega | rfl

private lemma drop_isYoungInterval : ∀ (k : ℕ) (bs : List (ℕ × ℕ)), IsYoungInterval bs →
    IsYoungInterval (bs.drop k) := by
  intro k bs hbs
  induction k generalizing bs with
  | zero => simpa using hbs
  | succ k ih =>
    cases bs with
    | nil => simpa using hbs
    | cons b bs' =>
      have hbs' : IsYoungInterval bs' :=
        ⟨(List.pairwise_cons.mp hbs.1).2, (List.pairwise_cons.mp hbs.2.1).2,
          fun p hp => hbs.2.2 p (List.mem_cons_of_mem _ hp)⟩
      simpa using ih bs' hbs'

private lemma intervalRows_card_cons (b : ℕ × ℕ) (bs' : List (ℕ × ℕ))
    (hbs : IsYoungInterval (b :: bs')) :
    ((intervalRows (b :: bs')).card : ℤ) =
      ∑ i : Fin (bs'.length + 1),
        (-1 : ℤ) ^ i.1 *
          ((((b :: bs')[i]).2 + 1 - b.1).choose (i.1 + 1) : ℤ) *
          ((intervalRows ((b :: bs').drop (i.1 + 1))).card : ℤ) := by
  let bs := b :: bs'
  let Bad : Fin bs.length → Finset (Finset ℕ × List ℕ) := fun i =>
    (Finset.Icc b.1 (bs[i]).2).powersetCard (i.1 + 1) ×ˢ intervalRows (bs.drop (i.1 + 1))
  let Good : Fin bs.length → Finset (Finset ℕ × List ℕ) := fun i =>
    (Bad i).filter fun p => ∃ m ∈ p.1, p.2.headD 0 ≤ m
  have hBad_card : ∀ i : Fin bs.length,
      (Bad i).card = ((bs[i]).2 + 1 - b.1).choose (i.1 + 1) *
        (intervalRows (bs.drop (i.1 + 1))).card := by
    intro i
    simp [Bad, Finset.card_product, Finset.card_powersetCard, Nat.card_Icc]
  have hGood0 : (Good 0).card = (intervalRows bs).card := by
    have hbs' := drop_isYoungInterval 1 bs hbs
    refine Finset.card_bij (fun p _ => (∑ m ∈ p.1, m) :: p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Good, Bad, Finset.mem_filter, Finset.mem_product,
        Finset.mem_powersetCard, Fin.val_zero, zero_add] at hp
      obtain ⟨⟨⟨hs_sub, hs_card⟩, hy⟩, ⟨m, hm, hmy⟩⟩ := hp
      obtain ⟨s_x, hs_eq⟩ := Finset.card_eq_one.mp hs_card
      rw [hs_eq, Finset.mem_singleton] at hm
      subst hm
      have hsum : ∑ x ∈ p.1, x = m := by rw [hs_eq, Finset.sum_singleton]
      rw [hsum]
      have hs_icc := hs_sub (by rw [hs_eq]; exact Finset.mem_singleton_self m)
      simp only [Finset.mem_Icc, Fin.getElem_fin, Fin.val_zero, bs, List.getElem_cons_zero] at hs_icc
      obtain ⟨hy_len, hy_pw, hy_bnd⟩ := (mem_intervalRows_iff bs' hbs' p.2).1 (by simpa [bs] using hy)
      rw [mem_intervalRows_iff bs hbs]
      refine ⟨by simp [bs, hy_len], pairwise_ge_cons_iff.mpr ⟨hmy, hy_pw⟩, ?_⟩
      intro ⟨tv, tlt⟩
      cases tv with
      | zero =>
        simp only [Fin.getElem_fin, bs, List.getElem_cons_zero, List.getD_cons_zero]
        exact hs_icc
      | succ k =>
        have hk : k < bs'.length := by simp [bs] at tlt; omega
        simpa [Fin.getElem_fin, bs] using hy_bnd ⟨k, hk⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Good, Bad, Finset.mem_filter, Finset.mem_product,
        Finset.mem_powersetCard, Fin.val_zero, zero_add] at hp₁ hp₂
      obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp hp₁.1.1.2
      obtain ⟨x₂, hx₂⟩ := Finset.card_eq_one.mp hp₂.1.1.2
      rw [hx₁, hx₂] at heq
      simp only [Finset.sum_singleton, List.cons.injEq] at heq
      ext1
      · rw [hx₁, hx₂, heq.1]
      · exact heq.2
    · intro z hz
      obtain ⟨hz_len, hz_pw, hz_bnd⟩ := (mem_intervalRows_iff bs hbs z).1 hz
      cases z with
      | nil => simp [bs] at hz_len
      | cons a y =>
        rw [pairwise_ge_cons_iff] at hz_pw
        have ha_bnd := hz_bnd 0
        simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero,
          List.getD_cons_zero, bs] at ha_bnd
        have hy_mem : y ∈ intervalRows (bs.drop 1) := by
          rw [mem_intervalRows_iff _ hbs']
          refine ⟨by simpa [bs] using hz_len, hz_pw.2, fun t' => ?_⟩
          have hbnd := hz_bnd ⟨t'.1 + 1, by have ht2 := t'.2; simp [bs] at ht2 ⊢; omega⟩
          simp only [Fin.getElem_fin, bs, List.getElem_cons_succ, List.getD_cons_succ] at hbnd
          exact hbnd
        refine ⟨({a}, y), ?_, by simp⟩
        simp only [Good, Bad, Finset.mem_filter, Finset.mem_product,
          Finset.mem_powersetCard, Fin.val_zero, zero_add]
        exact ⟨⟨⟨by simpa [Finset.singleton_subset_iff, Finset.mem_Icc, bs] using ha_bnd,
          Finset.card_singleton a⟩, hy_mem⟩, ⟨a, Finset.mem_singleton_self a, hz_pw.1⟩⟩
  have hBad_last : ∀ i : Fin bs.length, i.1 + 1 = bs.length → (Good i).card = (Bad i).card := by
    intro i hi
    congr 1
    rw [Finset.filter_eq_self]
    intro p hp
    simp only [Bad, Finset.mem_product, Finset.mem_powersetCard] at hp
    have hdrop : bs.drop (i.1 + 1) = [] := List.drop_of_length_le (by omega)
    have hlen := ((mem_intervalRows_iff (bs.drop (i.1 + 1))
      (drop_isYoungInterval (i.1 + 1) bs hbs) p.2).1 hp.2).1
    rw [hdrop, List.length_nil] at hlen
    have hy0 : p.2 = [] := List.length_eq_zero_iff.mp hlen
    obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < p.1.card)
    exact ⟨m, hm, by simp [hy0]⟩
  have hBad_step : ∀ (i : Fin bs.length) (hi : i.1 + 1 < bs.length),
      (Bad i).card = (Good i).card + (Good ⟨i.1 + 1, hi⟩).card := by
    intro i hi
    have hsub : Good i ⊆ Bad i := Finset.filter_subset _ _
    rw [← Finset.card_sdiff_add_card_eq_card hsub, add_comm]
    congr 1
    have hbs_i1 := drop_isYoungInterval (i.1 + 1) bs hbs
    have hbs_i2 := drop_isYoungInterval (i.1 + 2) bs hbs
    refine Finset.card_bij (fun p _ => (insert (p.2.headD 0) p.1, p.2.tail)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sdiff, Good, Bad, Finset.mem_filter, Finset.mem_product,
        Finset.mem_powersetCard] at hp
      obtain ⟨⟨⟨hs_sub, hs_card⟩, hy⟩, hnot⟩ := hp
      push Not at hnot
      have hnot' : ∀ m ∈ p.1, m < p.2.headD 0 := fun m hm => hnot ⟨⟨hs_sub, hs_card⟩, hy⟩ m hm
      obtain ⟨hy_len, hy_pw, hy_bnd⟩ := (mem_intervalRows_iff _ hbs_i1 p.2).1 hy
      have hy_ne : p.2 ≠ [] := by
        intro hnil
        rw [hnil] at hy_len
        simp at hy_len
        omega
      cases hpy : p.2 with
      | nil => exact absurd hpy hy_ne
      | cons y₀ y' =>
        simp only [hpy, List.headD_cons, List.tail_cons] at hnot' ⊢
        rw [hpy, pairwise_ge_cons_iff] at hy_pw
        have hy0_bnd := hy_bnd ⟨0, by simp; omega⟩
        simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_drop, add_zero,
          List.getD_cons_zero, hpy] at hy0_bnd
        obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (by omega : 0 < p.1.card)
        have hm₀_icc := Finset.mem_Icc.mp (hs_sub hm₀)
        have hy0_gt_m₀ : m₀ < y₀ := hnot' m₀ hm₀
        have hy0_not_mem : y₀ ∉ p.1 := fun h => Nat.lt_irrefl y₀ (hnot' y₀ h)
        have hs_ins_sub : insert y₀ p.1 ⊆ Finset.Icc b.1 (bs[i.1 + 1]).2 := by
          intro m hm
          rcases Finset.mem_insert.mp hm with rfl | hm_old
          · exact Finset.mem_Icc.mpr ⟨by omega, hy0_bnd.2⟩
          · have h1 := Finset.mem_Icc.mp (hs_sub hm_old)
            have h2 := hnot' m hm_old
            exact Finset.mem_Icc.mpr ⟨h1.1, by omega⟩
        have hy'_mem : y' ∈ intervalRows (bs.drop (i.1 + 2)) := by
          rw [mem_intervalRows_iff _ hbs_i2]
          refine ⟨by simp [hpy] at hy_len; simp; omega, hy_pw.2, fun t' => ?_⟩
          have ht1 := hy_bnd ⟨t'.1 + 1, by have := t'.2; simp only [List.length_drop] at this ⊢; omega⟩
          have hidx : i.1 + 1 + (t'.1 + 1) = i.1 + 2 + t'.1 := by omega
          simpa [hpy, List.getElem_drop, hidx] using ht1
        simp only [Good, Bad, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
        refine ⟨⟨⟨hs_ins_sub, ?_⟩, hy'_mem⟩, ⟨y₀, Finset.mem_insert_self _ _, hy_pw.1⟩⟩
        rw [Finset.card_insert_of_notMem hy0_not_mem, hs_card]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_sdiff, Good, Bad, Finset.mem_filter, Finset.mem_product,
        Finset.mem_powersetCard] at hp₁ hp₂
      have hnot₁ : ∀ m ∈ p₁.1, m < p₁.2.headD 0 := fun m hm =>
        Nat.lt_of_not_ge fun hle => hp₁.2 ⟨hp₁.1, m, hm, hle⟩
      have hnot₂ : ∀ m ∈ p₂.1, m < p₂.2.headD 0 := fun m hm =>
        Nat.lt_of_not_ge fun hle => hp₂.2 ⟨hp₂.1, m, hm, hle⟩
      have hy₁_len := ((mem_intervalRows_iff _ hbs_i1 p₁.2).1 hp₁.1.2).1
      have hy₂_len := ((mem_intervalRows_iff _ hbs_i1 p₂.2).1 hp₂.1.2).1
      cases h1 : p₁.2 with
      | nil => rw [h1] at hy₁_len; simp at hy₁_len; omega
      | cons a₁ t₁ =>
        cases h2 : p₂.2 with
        | nil => rw [h2] at hy₂_len; simp at hy₂_len; omega
        | cons a₂ t₂ =>
          simp only [h1, h2, List.headD_cons, List.tail_cons, Prod.mk.injEq] at heq
          obtain ⟨hs_eq, ht_eq⟩ := heq
          subst ht_eq
          have ha₁_max : ∀ m ∈ insert a₁ p₁.1, m ≤ a₁ := by
            intro m hm
            rcases Finset.mem_insert.mp hm with rfl | hm'
            · exact le_rfl
            · exact (hnot₁ m hm' |>.trans_eq (by simp [h1])).le
          have ha₂_max : ∀ m ∈ insert a₂ p₂.1, m ≤ a₂ := by
            intro m hm
            rcases Finset.mem_insert.mp hm with rfl | hm'
            · exact le_rfl
            · exact (hnot₂ m hm' |>.trans_eq (by simp [h2])).le
          have ha_eq : a₁ = a₂ := by
            have hle1 : a₁ ≤ a₂ := ha₂_max a₁ (hs_eq ▸ Finset.mem_insert_self _ _)
            have hle2 : a₂ ≤ a₁ := ha₁_max a₂ (hs_eq.symm ▸ Finset.mem_insert_self _ _)
            exact le_antisymm hle1 hle2
          subst ha_eq
          have hnot₁' : a₁ ∉ p₁.1 := fun h => by
            have := hnot₁ a₁ h; simp [h1] at this
          have hnot₂' : a₁ ∉ p₂.1 := fun h => by
            have := hnot₂ a₁ h; simp [h2] at this
          have hs_eq' : p₁.1 = p₂.1 := by
            rw [← Finset.erase_insert hnot₁', hs_eq, Finset.erase_insert hnot₂']
          ext1
          · exact hs_eq'
          · rw [h1, h2]
    · intro q hq
      simp only [Good, Bad, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hq
      obtain ⟨⟨⟨hs'_sub, hs'_card⟩, hy'⟩, ⟨m₀, hm₀, hm₀_ge⟩⟩ := hq
      have hs'_ne : q.1.Nonempty := Finset.card_pos.mp (by omega)
      let M := q.1.max' hs'_ne
      have hM_mem : M ∈ q.1 := Finset.max'_mem _ _
      have hM_ge : q.2.headD 0 ≤ M := hm₀_ge.trans (Finset.le_max' _ _ hm₀)
      have hM_icc := Finset.mem_Icc.mp (hs'_sub hM_mem)
      let s := q.1.erase M
      let y := M :: q.2
      have hs_sub : s ⊆ Finset.Icc b.1 (bs[i]).2 := by
        intro m hm
        have hm' := Finset.mem_Icc.mp (hs'_sub (Finset.mem_of_mem_erase hm))
        have hhi : (bs[i.1 + 1]).2 ≤ (bs[i]).2 := by
          have h_ant : (bs.getD (i.1 + 1) (0, 0)).2 ≤ (bs.getD i.1 (0, 0)).2 :=
            getD_antitone_snd hbs (Nat.le_succ i.1) hi
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2] at h_ant
          simpa using h_ant
        exact Finset.mem_Icc.mpr ⟨hm'.1, hm'.2.trans hhi⟩
      have hs_card : s.card = i.1 + 1 := by
        rw [Finset.card_erase_of_mem hM_mem, hs'_card]
        rfl
      obtain ⟨hy'_len, hy'_pw, hy'_bnd⟩ := (mem_intervalRows_iff _ hbs_i2 q.2).1 hy'
      have hy_mem : y ∈ intervalRows (bs.drop (i.1 + 1)) := by
        rw [mem_intervalRows_iff _ hbs_i1]
        refine ⟨by simp [y, hy'_len]; omega, pairwise_ge_cons_iff.mpr ⟨hM_ge, hy'_pw⟩, fun t => ?_⟩
        by_cases ht0 : t.1 = 0
        · simp only [Fin.getElem_fin, ht0, List.getElem_drop, add_zero,
            List.getD_cons_zero, y]
          have hlo : (bs[i.1 + 1]).1 ≤ b.1 := by
            have h_ant : (bs.getD (i.1 + 1) (0, 0)).1 ≤ (bs.getD 0 (0, 0)).1 :=
              getD_antitone_fst hbs (Nat.zero_le (i.1 + 1)) hi
            have hb0 : bs.getD 0 (0, 0) = b := by simp [bs]
            rw [hb0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h_ant
            simpa using h_ant
          exact ⟨hlo.trans hM_icc.1, hM_icc.2⟩
        · have ht_drop : t.1 - 1 < (bs.drop (i.1 + 2)).length := by
            have ht2 := t.2
            simp only [List.length_drop] at ht2 ⊢
            omega
          have ht1 := hy'_bnd ⟨t.1 - 1, ht_drop⟩
          have hidx : i.1 + 1 + t.1 = i.1 + 2 + (t.1 - 1) := by omega
          have hget : y.getD t.1 0 = q.2.getD (t.1 - 1) 0 := by
            conv_lhs => rw [show t.1 = (t.1 - 1) + 1 by omega]
            simp [y]
          simp only [Fin.getElem_fin, List.getElem_drop, hidx, hget]
          simpa [List.getElem_drop] using ht1
      have hnot : (s, y) ∉ Good i := by
        simp only [Good, Finset.mem_filter]
        rintro ⟨-, m, hm, hmy⟩
        have hm_lt : m < M := lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_of_mem_erase hm))
          (Finset.ne_of_mem_erase hm)
        simp [y] at hmy
        omega
      refine ⟨(s, y), Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨hs_sub, hs_card⟩, hy_mem⟩, hnot⟩, ?_⟩
      ext1
      · simp [s, y, Finset.insert_erase hM_mem]
      · rfl
  have htel : ∀ k : ℕ, k ≤ bs.length →
      ∑ j ∈ Finset.range k,
        (-1 : ℤ) ^ j * (if h : j < bs.length then ((Bad ⟨j, h⟩).card : ℤ) else 0) =
      (Good 0).card - (-1 : ℤ) ^ k *
        if h : k < bs.length then ((Good ⟨k, h⟩).card : ℤ) else 0 := by
    intro k hk
    induction k with
    | zero => simp [bs]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
      have hk_lt : k < bs.length := hk
      simp only [dif_pos hk_lt]
      by_cases hk1 : k + 1 < bs.length
      · simp only [dif_pos hk1]
        have hstep := hBad_step ⟨k, hk_lt⟩ hk1
        have hstepZ : ((Bad ⟨k, hk_lt⟩).card : ℤ) =
            (Good ⟨k, hk_lt⟩).card + (Good ⟨k + 1, hk1⟩).card := by exact_mod_cast hstep
        rw [hstepZ, pow_succ]
        ring
      · simp only [dif_neg hk1]
        have hlast := hBad_last ⟨k, hk_lt⟩ (by dsimp; omega)
        have hlastZ : ((Bad ⟨k, hk_lt⟩).card : ℤ) = (Good ⟨k, hk_lt⟩).card := by
          exact_mod_cast hlast.symm
        rw [hlastZ]
        ring
  have htel_full := htel bs.length le_rfl
  simp only [lt_irrefl, ↓reduceDIte, mul_zero, sub_zero] at htel_full
  rw [hGood0] at htel_full
  have hsum_eq : ∑ i : Fin bs.length,
      (-1 : ℤ) ^ i.1 * (((bs[i]).2 + 1 - b.1).choose (i.1 + 1) : ℤ) *
        ((intervalRows (bs.drop (i.1 + 1))).card : ℤ) =
      ∑ j ∈ Finset.range bs.length,
        (-1 : ℤ) ^ j * if h : j < bs.length then ((Bad ⟨j, h⟩).card : ℤ) else 0 := by
    rw [← Finset.sum_coe_sort (Finset.range bs.length)]
    refine Finset.sum_bij (fun i _ => ⟨i.1, Finset.mem_range.mpr i.2⟩) ?_ ?_ ?_ ?_
    · intro i _; simp
    · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg Subtype.val h)
    · intro j _; exact ⟨⟨j.1, Finset.mem_range.mp j.2⟩, Finset.mem_univ _, rfl⟩
    · intro i _
      simp only [dif_pos i.2, hBad_card i, Nat.cast_mul, mul_assoc]
  exact (hsum_eq.trans htel_full).symm

private lemma intervalRows_card_nil : (intervalRows []).card = 1 := by
  simp [intervalRows, heights, rowShapes]

private lemma kreweras_det_eq_card_aux : ∀ (n : ℕ) (bs : List (ℕ × ℕ)),
    bs.length ≤ n → IsYoungInterval bs →
    ((intervalRows bs).card : ℤ) = (krewerasMatrix bs).det := by
  intro n
  induction n with
  | zero =>
    intro bs hlen _
    have h0 : bs = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst h0
    rw [intervalRows_card_nil, krewerasMatrix_det_nil]
    norm_num
  | succ n ih =>
    intro bs hlen hbs
    cases bs with
    | nil =>
      rw [intervalRows_card_nil, krewerasMatrix_det_nil]
      norm_num
    | cons b bs' =>
      rw [intervalRows_card_cons b bs' hbs, krewerasMatrix_det_cons b bs']
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdrop_len : ((b :: bs').drop (i.1 + 1)).length ≤ n := by
        simp at hlen ⊢; omega
      have hdrop_int := drop_isYoungInterval (i.1 + 1) (b :: bs') hbs
      rw [ih _ hdrop_len hdrop_int]

private lemma kreweras_det_eq_card (bs : List (ℕ × ℕ)) (hbs : IsYoungInterval bs) :
    ((intervalRows bs).card : ℤ) = (krewerasMatrix bs).det :=
  kreweras_det_eq_card_aux bs.length bs le_rfl hbs

theorem OMA.solution : type_of% @OMA.S_mo_324546.main := by
  intro bs hbs
  constructor
  · rw [edgeCount_eq_sum_removable bs hbs, intervalRows, Finset.sum_biUnion (rowShapes_disjoint bs hbs)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (rowDP_spec bs hbs j).2.symm
  · rw [edgeCount_eq_sum_removable bs hbs, sum_removable_eq_sum_shiftBounds bs hbs]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact kreweras_det_eq_card (shiftBounds bs i) (shiftBounds_isYoungInterval bs hbs ⟨i, hi.1⟩ hi.2)
