import OMAStatements.S_mo_143389

private def visitBound (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * N * (visitBound N k + 1)

private lemma uses_le_of_adj {V : Type} [DecidableEq V] (w : ℕ → V) (T : ℕ) (u z : V) :
    OMA.S_mo_143389.uses w T u z ≤
      2 * ((Finset.range T).filter (fun s => w s = z)).card + 1 := by
  unfold OMA.S_mo_143389.uses
  have hsub : (Finset.range T).filter (fun s => s(w s, w (s + 1)) = s(u, z)) ⊆
      (Finset.range T).filter (fun s => w s = z) ∪
        (Finset.range T).filter (fun s => w (s + 1) = z) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Sym2.eq_iff] at hs ⊢
    rcases hs.2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr ⟨hs.1, h2⟩
    · exact Or.inl ⟨hs.1, h1⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h2 : ((Finset.range T).filter (fun s => w (s + 1) = z)).card ≤
      ((Finset.range T).filter (fun s => w s = z)).card + 1 := by
    have hinj : ((Finset.range T).filter (fun s => w (s + 1) = z)).card ≤
        ((Finset.range (T + 1)).filter (fun t => w t = z)).card := by
      refine Finset.card_le_card_of_injOn (fun s => s + 1) ?_ ?_
      · intro s hs
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs ⊢
        exact ⟨Nat.succ_lt_succ hs.1, hs.2⟩
      · intro a _ b _ hab
        exact Nat.succ.inj hab
    refine hinj.trans ?_
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem]
      simp
    · exact Nat.le_succ _
  omega

private lemma uses_mono_time {V : Type} [DecidableEq V] (w : ℕ → V) {s T : ℕ} (h : s ≤ T)
    (a b : V) : OMA.S_mo_143389.uses w s a b ≤ OMA.S_mo_143389.uses w T a b := by
  unfold OMA.S_mo_143389.uses
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private lemma card_visits_le_adj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : ℕ → V) (hw : OMA.S_mo_143389.IsGreedyWalk G w)
    (T : ℕ) (u z : V) (hadj : G.Adj u z) :
    ((Finset.range T).filter (fun s => w s = u)).card ≤
      Fintype.card V * (OMA.S_mo_143389.uses w T u z + 1) := by
  let S := (Finset.range T).filter (fun s => w s = u)
  let S1 := S.filter (fun s => s = 0 ∨ w (s - 1) = z)
  let S2 := S \ S1
  have hS : S.card = S1.card + S2.card := (Finset.card_sdiff_add_card_inter S S1).symm.trans (by
    have hinter : S ∩ S1 = S1 := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [hinter, add_comm])
  have hS1 : S1.card ≤ OMA.S_mo_143389.uses w T u z + 1 := by
    have hsplit : S1 ⊆ insert 0 (S1.erase 0) := fun x hx => by
      by_cases hx0 : x = 0
      · subst hx0; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx0, hx⟩)
    refine (Finset.card_le_card hsplit).trans ((Finset.card_insert_le _ _).trans ?_)
    have h_erase : (S1.erase 0).card ≤ OMA.S_mo_143389.uses w T u z := by
      unfold OMA.S_mo_143389.uses
      refine Finset.card_le_card_of_injOn (fun s => s - 1) ?_ ?_
      · intro s hs
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_range, S1, S]
          at hs ⊢
        obtain ⟨hs0, ⟨hsT, hwu⟩, hs_cond⟩ := hs
        have hws : w (s - 1) = z := hs_cond.resolve_left hs0
        refine ⟨lt_of_le_of_lt (Nat.sub_le s 1) hsT, ?_⟩
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hs0), hwu, hws, Sym2.eq_swap]
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_erase] at ha hb
        dsimp only at hab
        omega
    omega
  have hS2 : S2.card ≤ (Fintype.card V - 1) * (OMA.S_mo_143389.uses w T u z + 1) := by
    have hcard_erase : (Finset.univ.erase u).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    rw [← hcard_erase, ← Finset.card_range (OMA.S_mo_143389.uses w T u z + 1),
      ← Finset.card_product]
    refine Finset.card_le_card_of_injOn
        (fun s => (w (s + 1), OMA.S_mo_143389.uses w s u (w (s + 1)))) ?_ ?_
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range,
        not_and, not_or, S2, S1, S] at hs ⊢
      obtain ⟨⟨hsT, hwu⟩, hs_not⟩ := hs
      have hs_not' := hs_not ⟨hsT, hwu⟩
      have hs0 : s ≠ 0 := hs_not'.1
      have hwprev : w (s - 1) ≠ z := hs_not'.2
      have hsucc : s - 1 + 1 = s := Nat.sub_add_cancel (Nat.pos_of_ne_zero hs0)
      have hadj_s : G.Adj (w (s - 1 + 1)) z := by rw [hsucc, hwu]; exact hadj
      have hgreedy := hw.2.2 (s - 1) z hadj_s hwprev.symm
      have hle : OMA.S_mo_143389.uses w s u (w (s + 1)) ≤ OMA.S_mo_143389.uses w T u z := by
        have h1 := hgreedy.2
        rw [hsucc, hwu, show s - 1 + 2 = s + 1 by omega] at h1
        exact h1.trans (uses_mono_time w hsT.le u z)
      have hne_u : w (s + 1) ≠ u := by
        intro h_eq
        have hadj' := hw.1 s
        rw [hwu, h_eq] at hadj'
        exact hadj'.ne rfl
      simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_range]
      exact ⟨hne_u, Nat.lt_succ_of_le hle⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter, S2, S] at ha hb
      have hwa : w a = u := ha.1.2
      have hwb : w b = u := hb.1.2
      have hwsucc : w (a + 1) = w (b + 1) := (Prod.mk.inj hab).1
      have huse : OMA.S_mo_143389.uses w a u (w (a + 1)) =
          OMA.S_mo_143389.uses w b u (w (b + 1)) := (Prod.mk.inj hab).2
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exfalso
        have hlt_use : OMA.S_mo_143389.uses w a u (w (b + 1)) <
            OMA.S_mo_143389.uses w b u (w (b + 1)) := by
          unfold OMA.S_mo_143389.uses
          refine Finset.card_lt_card ⟨Finset.filter_subset_filter _ (Finset.range_mono hlt.le), ?_⟩
          intro hsub'
          have ha_mem : a ∈ (Finset.range b).filter
              (fun s => s(w s, w (s + 1)) = s(u, w (b + 1))) := by
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨hlt, by rw [hwa, hwsucc]⟩
          have := hsub' ha_mem
          simp only [Finset.mem_filter, Finset.mem_range] at this
          exact lt_irrefl a this.1
        rw [hwsucc] at huse
        omega
      · rfl
      · exfalso
        have hlt_use : OMA.S_mo_143389.uses w b u (w (a + 1)) <
            OMA.S_mo_143389.uses w a u (w (a + 1)) := by
          unfold OMA.S_mo_143389.uses
          refine Finset.card_lt_card ⟨Finset.filter_subset_filter _ (Finset.range_mono hgt.le), ?_⟩
          intro hsub'
          have hb_mem : b ∈ (Finset.range a).filter
              (fun s => s(w s, w (s + 1)) = s(u, w (a + 1))) := by
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨hgt, by rw [hwb, hwsucc]⟩
          have := hsub' hb_mem
          simp only [Finset.mem_filter, Finset.mem_range] at this
          exact lt_irrefl b this.1
        rw [← hwsucc] at huse
        omega
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  calc S.card = S1.card + S2.card := hS
    _ ≤ (OMA.S_mo_143389.uses w T u z + 1) +
        (Fintype.card V - 1) * (OMA.S_mo_143389.uses w T u z + 1) := Nat.add_le_add hS1 hS2
    _ = Fintype.card V * (OMA.S_mo_143389.uses w T u z + 1) := by
        rw [add_comm, ← Nat.add_one_mul, Nat.sub_add_cancel hpos]

theorem OMA.solution : type_of% @OMA.S_mo_143389.main := by
  refine ⟨fun N => N * visitBound N N + 1, ?_⟩
  intro V _ _ G hconn w hw v₀
  by_contra hno
  push Not at hno
  set N := Fintype.card V
  set T := N * visitBound N N + 1
  have hwalk_bound : ∀ k : ℕ, ∀ u : V, ∀ p : G.Walk u v₀, p.length ≤ k →
      ((Finset.range T).filter (fun s => w s = u)).card ≤ visitBound N k := by
    intro k
    induction k with
    | zero =>
      intro u p hp
      cases p with
      | nil =>
        have hemp : (Finset.range T).filter (fun s => w s = v₀) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro s hs
          exact hno s (Finset.mem_range.mp hs).le
        rw [hemp, Finset.card_empty]
        rfl
      | cons _ _ =>
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega
    | succ k ih =>
      intro u p hp
      cases p with
      | nil =>
        have hemp : (Finset.range T).filter (fun s => w s = v₀) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro s hs
          exact hno s (Finset.mem_range.mp hs).le
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
      | @cons _ z _ hadj p' =>
        have hp' : p'.length ≤ k := by simp only [SimpleGraph.Walk.length_cons] at hp; omega
        have h_z := ih z p' hp'
        have h_u := card_visits_le_adj G w hw T u z hadj
        have h_uses := uses_le_of_adj w T u z
        calc ((Finset.range T).filter (fun s => w s = u)).card
            ≤ N * (OMA.S_mo_143389.uses w T u z + 1) := h_u
          _ ≤ N * (2 * ((Finset.range T).filter (fun s => w s = z)).card + 2) := by
              exact Nat.mul_le_mul_left N (Nat.succ_le_succ h_uses)
          _ ≤ N * (2 * visitBound N k + 2) := by
              exact Nat.mul_le_mul_left N (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h_z) 2)
          _ = 2 * N * (visitBound N k + 1) := by ring
          _ = visitBound N (k + 1) := rfl
  have hall : ∀ u : V, ((Finset.range T).filter (fun s => w s = u)).card ≤ visitBound N N := by
    intro u
    obtain ⟨p⟩ := hconn u v₀
    let q := p.toPath
    have hq_len : q.1.length ≤ N := by
      have hlen : q.1.length + 1 = q.1.support.length := SimpleGraph.Walk.length_support q.1 |>.symm
      have hsup : q.1.support.length ≤ N := q.2.support_nodup.length_le_card
      omega
    exact hwalk_bound N u q.1 hq_len
  have hsum : T ≤ N * visitBound N N := by
    calc T = (Finset.range T).card := (Finset.card_range T).symm
      _ = ∑ u : V, ((Finset.range T).filter (fun s => w s = u)).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := w) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
      _ ≤ ∑ _u : V, visitBound N N := Finset.sum_le_sum (fun u _ => hall u)
      _ = N * visitBound N N := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega
