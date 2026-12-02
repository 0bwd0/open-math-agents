import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R1_H1_R1
-- Credit: @Oceanswave

/-!
# Brooks' theorem for graphs of maximum degree at most 5

Proves `opg-coloring-the-union-of-degenerate-graphs.R1.H1.R1.H1`: every finite graph `G` with
maximum degree at most `5` that is not `5`-colorable contains a `6`-clique (`K₆`).

We prove general Brooks' theorem for all `k ≥ 3` on arbitrary finite vertex subsets `S : Finset V`
by strong induction on `S.card`:
1. **Reverse-BFS greedy list-coloring** (`greedy_color_on`): on a connected subset `S` rooted at
   `r ∈ S`, peeling a vertex `u ∈ S` maximizing step-distance from `r` keeps `S.erase u` connected,
   allowing `u` to be colored first whenever every `v ≠ r` satisfies `|L v| ≥ deg_S v` and `r`
   satisfies `|L r| > deg_S r`.
2. **Cherry coloring** (`cherry_color_on`): coloring two non-adjacent neighbors `a, b` of `r` with
   the same color when `(S.erase a).erase b` is connected gives `r` two fewer uncolored neighbors
   and only one forbidden color, so `greedy_color_on` extends the coloring to all of `S`.
3. **Minimal counterexample reduction**: a smallest non-`k`-colorable, `K_{k+1}`-free subset `S`
   is connected, `k`-regular, `2`-connected, and not a clique.
   - If some `S.erase x` is `2`-connected, pick `r ∈ N_S(x)` and a neighbor `b ∈ N_S(r)` non-adjacent
     to `x`; then `(x, b, r)` is a good cherry.
   - Otherwise, for any `r ∈ S`, `H = S.erase r` has a cut-vertex; choosing two disjoint minimal
     cut-components `(c₁, C₁)` and `(c₂, C₂)` of `H`, `2`-connectedness of `S` provides neighbors
     `a ∈ C₁` and `b ∈ C₂` of `r` (non-adjacent since `C₁, C₂` are separated), while minimality
     and `k ≥ 3` guarantee that `(S.erase a).erase b` is connected, yielding a good cherry `(a, b, r)`.
-/

open SimpleGraph

private def ProperOn {V : Type*} (G : SimpleGraph V) (S : Finset V) {k : ℕ}
    (c : V → Fin k) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v

private def ReachSteps {V : Type*} (G : SimpleGraph V) (S : Finset V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | n + 1, u, v => ∃ w ∈ S, ReachSteps G S n u w ∧ G.Adj w v

private def ReachIn {V : Type*} (G : SimpleGraph V) (S : Finset V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ G.Adj x y) u v

private def ConnOn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ReachIn G S u v

private lemma reachIn_symm {V : Type*} {G : SimpleGraph V} {S : Finset V} {u v : V}
    (h : ReachIn G S u v) : ReachIn G S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

private lemma reachIn_mono {V : Type*} {G : SimpleGraph V} {S T : Finset V}
    (hST : S ⊆ T) {u v : V} (h : ReachIn G S u v) : ReachIn G T u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih ⟨hST hstep.1, hST hstep.2.1, hstep.2.2⟩

private lemma reachIn_iff_reachSteps {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {u v : V} (_hu : u ∈ S) (hv : v ∈ S) :
    ReachIn G S u v ↔ ∃ n : ℕ, ReachSteps G S n u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨n, hn⟩ := ih hstep.1
      exact ⟨n + 1, _, hstep.1, hn, hstep.2.2⟩
  · rintro ⟨n, hn⟩
    induction n generalizing v with
    | zero =>
      cases hn
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      obtain ⟨w, hwS, hnw, hwv⟩ := hn
      exact Relation.ReflTransGen.tail (ih hwS hnw) ⟨hwS, hv, hwv⟩

private lemma greedy_color_on {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} :
    ∀ (m : ℕ) (S : Finset V) (r : V) (L : V → Finset (Fin k)),
      S.card = m → r ∈ S → ConnOn G S →
      (∀ v ∈ S, v ≠ r → (S.filter (G.Adj v)).card ≤ (L v).card) →
      (S.filter (G.Adj r)).card < (L r).card →
      ∃ c : V → Fin k, (∀ v ∈ S, c v ∈ L v) ∧ ProperOn G S c := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    classical
    intro S r L hm hrS hconn hdeg hdegr
    have hex_steps : ∀ v ∈ S, ∃ n : ℕ, ReachSteps G S n r v := fun v hv =>
      (reachIn_iff_reachSteps hrS hv).mp (hconn r hrS v hv)
    let distR : V → ℕ := fun v => if hv : v ∈ S then Nat.find (hex_steps v hv) else 0
    have hdist_r : distR r = 0 := by
      dsimp only [distR]
      rw [dif_pos hrS]
      exact Nat.eq_zero_of_le_zero (Nat.find_min' (hex_steps r hrS) rfl)
    have hdist_le : ∀ v (hv : v ∈ S) (n : ℕ), ReachSteps G S n r v → distR v ≤ n := by
      intro v hv n hn
      dsimp only [distR]
      rw [dif_pos hv]
      exact Nat.find_min' (hex_steps v hv) hn
    have hdist_spec : ∀ v (hv : v ∈ S), ReachSteps G S (distR v) r v := by
      intro v hv
      dsimp only [distR]
      rw [dif_pos hv]
      exact Nat.find_spec (hex_steps v hv)
    obtain ⟨u, huS, hu_max⟩ := Finset.exists_max_image S distR ⟨r, hrS⟩
    by_cases hur : u = r
    · have hS_eq : S = {r} := by
        ext v
        simp only [Finset.mem_singleton]
        constructor
        · intro hv
          have hle : distR v ≤ 0 := by
            have := hu_max v hv
            rw [hur, hdist_r] at this
            exact this
          have h0 : distR v = 0 := Nat.eq_zero_of_le_zero hle
          have hs := hdist_spec v hv
          rw [h0] at hs
          exact hs.symm
        · rintro rfl
          exact hrS
      have hLr_ne : (L r).Nonempty := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hdegr)
      obtain ⟨α, hα⟩ := hLr_ne
      refine ⟨fun _ => α, fun v hv => ?_, fun a ha b hb hab => ?_⟩
      · rw [hS_eq, Finset.mem_singleton] at hv
        rw [hv]
        exact hα
      · rw [hS_eq, Finset.mem_singleton] at ha hb
        rw [ha, hb] at hab
        exact False.elim (G.ne_of_adj hab rfl)
    · have hdist_u_pos : 0 < distR u := by
        by_contra h0
        have hz : distR u = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)
        have hs := hdist_spec u huS
        rw [hz] at hs
        exact hur hs.symm
      have hu_has_nbr : ∃ w ∈ S, G.Adj u w := by
        cases hd : distR u with
        | zero => omega
        | succ d =>
          have hs := hdist_spec u huS
          rw [hd] at hs
          obtain ⟨w, hwS, _, hwu⟩ := hs
          exact ⟨w, hwS, hwu.symm⟩
      have hLu_ne : (L u).Nonempty := by
        apply Finset.card_pos.mp
        obtain ⟨w, hwS, huw⟩ := hu_has_nbr
        have h1 : 1 ≤ (S.filter (G.Adj u)).card :=
          Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwS, huw⟩⟩
        exact lt_of_lt_of_le (by omega) (hdeg u huS hur)
      obtain ⟨α, hα⟩ := hLu_ne
      let S' : Finset V := S.erase u
      have hrS' : r ∈ S' := Finset.mem_erase.mpr ⟨Ne.symm hur, hrS⟩
      have hS'_card : S'.card < m := by
        rw [← hm]
        exact Finset.card_erase_lt_of_mem huS
      have hreach_S' : ∀ v ∈ S', ReachIn G S' r v := by
        have hstep_reach : ∀ n : ℕ, ∀ v ∈ S, n < distR u → ReachSteps G S n r v → ReachIn G S' r v := by
          intro n
          induction n with
          | zero =>
            intro v _ _ h0
            cases h0
            exact Relation.ReflTransGen.refl
          | succ n ihn =>
            intro v hvS hlt hstep
            obtain ⟨w, hwS, hnw, hwv⟩ := hstep
            have hw_lt : distR w ≤ n := hdist_le w hwS n hnw
            have hv_ne : v ≠ u := by
              intro hvu
              have hle : distR u ≤ n + 1 := hvu ▸ hdist_le v hvS (n + 1) ⟨w, hwS, hnw, hwv⟩
              omega
            have hw_ne : w ≠ u := by
              intro hwu
              rw [hwu] at hw_lt
              omega
            have h1 : ReachIn G S' r w := ihn w hwS (by omega) hnw
            exact Relation.ReflTransGen.tail h1
              ⟨Finset.mem_erase.mpr ⟨hw_ne, hwS⟩, Finset.mem_erase.mpr ⟨hv_ne, hvS⟩, hwv⟩
        intro v hvS'
        have hvne : v ≠ u := (Finset.mem_erase.mp hvS').1
        have hvS : v ∈ S := (Finset.mem_erase.mp hvS').2
        cases hd : distR v with
        | zero =>
          have hs := hdist_spec v hvS
          rw [hd] at hs
          cases hs
          exact Relation.ReflTransGen.refl
        | succ d =>
          have hs := hdist_spec v hvS
          rw [hd] at hs
          obtain ⟨w, hwS, hdw, hwv⟩ := hs
          have hdv_le : d + 1 ≤ distR u := hd ▸ hu_max v hvS
          have hw_ne : w ≠ u := by
            intro hwu
            have hle := hdist_le w hwS d hdw
            rw [hwu] at hle
            omega
          have h1 : ReachIn G S' r w := hstep_reach d w hwS (by omega) hdw
          exact Relation.ReflTransGen.tail h1
            ⟨Finset.mem_erase.mpr ⟨hw_ne, hwS⟩, hvS', hwv⟩
      have hconn' : ConnOn G S' := fun a ha b hb =>
        Relation.ReflTransGen.trans (reachIn_symm (hreach_S' a ha)) (hreach_S' b hb)
      let L' : V → Finset (Fin k) := fun v => if G.Adj v u then (L v).erase α else L v
      have hdeg_drop : ∀ v ∈ S',
          (S'.filter (G.Adj v)).card =
            if G.Adj v u then (S.filter (G.Adj v)).card - 1 else (S.filter (G.Adj v)).card := by
        intro v hvS'
        have hfilt : S'.filter (G.Adj v) = (S.filter (G.Adj v)).erase u := by
          ext x
          simp only [S', Finset.mem_filter, Finset.mem_erase]
          tauto
        rw [hfilt]
        split_ifs with hadj
        · exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨huS, hadj⟩)
        · rw [Finset.erase_eq_of_notMem (fun h => hadj (Finset.mem_filter.mp h).2)]
      have hL'_card : ∀ v, (L' v).card ≥ if G.Adj v u then (L v).card - 1 else (L v).card := by
        intro v
        dsimp only [L']
        split_ifs
        · by_cases hmem : α ∈ L v
          · rw [Finset.card_erase_of_mem hmem]
          · rw [Finset.erase_eq_of_notMem hmem]
            omega
        · exact le_rfl
      have hdeg' : ∀ v ∈ S', v ≠ r → (S'.filter (G.Adj v)).card ≤ (L' v).card := by
        intro v hvS' hvr
        have h0 := hdeg v (Finset.mem_erase.mp hvS').2 hvr
        have h1 := hdeg_drop v hvS'
        have h2 := hL'_card v
        split_ifs at h1 h2 <;> omega
      have hdegr' : (S'.filter (G.Adj r)).card < (L' r).card := by
        have h1 := hdeg_drop r hrS'
        have h2 := hL'_card r
        split_ifs at h1 h2 with hadj
        · have hpos : 1 ≤ (S.filter (G.Adj r)).card :=
            Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huS, hadj⟩⟩
          omega
        · omega
      obtain ⟨c', hc'_L, hc'_prop⟩ := ih S'.card hS'_card S' r L' rfl hrS' hconn' hdeg' hdegr'
      let c : V → Fin k := Function.update c' u α
      refine ⟨c, ?_, ?_⟩
      · intro v hvS
        by_cases hvu : v = u
        · subst hvu
          simpa [c] using hα
        · have hvS' : v ∈ S' := Finset.mem_erase.mpr ⟨hvu, hvS⟩
          have hvL' := hc'_L v hvS'
          dsimp only [c]
          rw [Function.update_of_ne hvu]
          dsimp only [L'] at hvL'
          split_ifs at hvL'
          · exact Finset.mem_of_mem_erase hvL'
          · exact hvL'
      · intro x hxS y hyS hxy
        dsimp only [c]
        by_cases hxu : x = u
        · subst hxu
          have hyu : y ≠ x := (G.ne_of_adj hxy).symm
          rw [Function.update_self, Function.update_of_ne hyu]
          have hyL' := hc'_L y (Finset.mem_erase.mpr ⟨hyu, hyS⟩)
          dsimp only [L'] at hyL'
          rw [if_pos hxy.symm] at hyL'
          exact (Finset.mem_erase.mp hyL').1.symm
        · by_cases hyu : y = u
          · subst hyu
            rw [Function.update_of_ne hxu, Function.update_self]
            have hxL' := hc'_L x (Finset.mem_erase.mpr ⟨hxu, hxS⟩)
            dsimp only [L'] at hxL'
            rw [if_pos hxy] at hxL'
            exact (Finset.mem_erase.mp hxL').1
          · rw [Function.update_of_ne hxu, Function.update_of_ne hyu]
            exact hc'_prop x (Finset.mem_erase.mpr ⟨hxu, hxS⟩) y (Finset.mem_erase.mpr ⟨hyu, hyS⟩) hxy

private lemma cherry_color_on {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) {S : Finset V} (hdeg : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ k)
    {a b r : V} (ha : a ∈ S) (hb : b ∈ S) (hr : r ∈ S) (hab : a ≠ b)
    (har : G.Adj a r) (hbr : G.Adj b r) (hnab : ¬ G.Adj a b)
    (hconn : ConnOn G ((S.erase a).erase b)) :
    ∃ c : V → Fin k, ProperOn G S c := by
  classical
  let z : Fin k := ⟨0, by omega⟩
  let S' : Finset V := (S.erase a).erase b
  have hra : r ≠ a := (G.ne_of_adj har).symm
  have hrb : r ≠ b := (G.ne_of_adj hbr).symm
  have hrS' : r ∈ S' := Finset.mem_erase.mpr ⟨hrb, Finset.mem_erase.mpr ⟨hra, hr⟩⟩
  let L : V → Finset (Fin k) := fun v =>
    if G.Adj v a ∨ G.Adj v b then Finset.univ.erase z else Finset.univ
  have hdeg' : ∀ v ∈ S', v ≠ r → (S'.filter (G.Adj v)).card ≤ (L v).card := by
    intro v hvS' _
    have hvS : v ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hvS').2).2
    have hfilt : S'.filter (G.Adj v) = ((S.filter (G.Adj v)).erase a).erase b := by
      ext x
      simp only [S', Finset.mem_filter, Finset.mem_erase]
      tauto
    have hv_le := hdeg v hvS
    dsimp only [L]
    split_ifs with hadj
    · have hcardL : (Finset.univ.erase z : Finset (Fin k)).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
      rw [hcardL, hfilt]
      rcases hadj with hva | hvb
      · have h1 : ((S.filter (G.Adj v)).erase a).card = (S.filter (G.Adj v)).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, hva⟩)
        have h2 : (((S.filter (G.Adj v)).erase a).erase b).card ≤ ((S.filter (G.Adj v)).erase a).card :=
          Finset.card_erase_le
        omega
      · have h1 : b ∈ (S.filter (G.Adj v)).erase a :=
          Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_filter.mpr ⟨hb, hvb⟩⟩
        have h2 := Finset.card_erase_of_mem h1
        have h3 : ((S.filter (G.Adj v)).erase a).card ≤ (S.filter (G.Adj v)).card := Finset.card_erase_le
        omega
    · have hsub : S'.filter (G.Adj v) ⊆ S.filter (G.Adj v) := fun x hx =>
        Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2).2,
          (Finset.mem_filter.mp hx).2⟩
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_le_card hsub).trans hv_le
  have hdegr' : (S'.filter (G.Adj r)).card < (L r).card := by
    have hfilt : S'.filter (G.Adj r) = ((S.filter (G.Adj r)).erase a).erase b := by
      ext x
      simp only [S', Finset.mem_filter, Finset.mem_erase]
      tauto
    have ha_in : a ∈ S.filter (G.Adj r) := Finset.mem_filter.mpr ⟨ha, har.symm⟩
    have hb_in : b ∈ (S.filter (G.Adj r)).erase a :=
      Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_filter.mpr ⟨hb, hbr.symm⟩⟩
    have h1 := Finset.card_erase_of_mem ha_in
    have h2 := Finset.card_erase_of_mem hb_in
    have hr_le := hdeg r hr
    have hr_ge2 : 2 ≤ (S.filter (G.Adj r)).card := by
      have hpair : ({a, b} : Finset V) ⊆ S.filter (G.Adj r) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ha_in
        · rw [Finset.mem_singleton.mp hx]
          exact Finset.mem_filter.mpr ⟨hb, hbr.symm⟩
      have hc := Finset.card_le_card hpair
      rw [Finset.card_pair hab] at hc
      exact hc
    dsimp only [L]
    rw [if_pos (Or.inl har.symm), Finset.card_erase_of_mem (Finset.mem_univ z),
      Finset.card_univ, Fintype.card_fin, hfilt]
    omega
  obtain ⟨c', hc'_L, hc'_prop⟩ := greedy_color_on G S'.card S' r L rfl hrS' hconn hdeg' hdegr'
  let c : V → Fin k := fun v => if v = a ∨ v = b then z else c' v
  refine ⟨c, fun x hx y hy hxy => ?_⟩
  dsimp only [c]
  by_cases hxab : x = a ∨ x = b
  · by_cases hyab : y = a ∨ y = b
    · rcases hxab with rfl | rfl <;> rcases hyab with rfl | rfl
      · exact False.elim (G.ne_of_adj hxy rfl)
      · exact False.elim (hnab hxy)
      · exact False.elim (hnab hxy.symm)
      · exact False.elim (G.ne_of_adj hxy rfl)
    · rw [if_pos hxab, if_neg hyab]
      have hyS' : y ∈ S' := Finset.mem_erase.mpr ⟨fun h => hyab (Or.inr h),
        Finset.mem_erase.mpr ⟨fun h => hyab (Or.inl h), hy⟩⟩
      have hyL := hc'_L y hyS'
      have hyadj : G.Adj y a ∨ G.Adj y b := by
        rcases hxab with rfl | rfl
        · exact Or.inl hxy.symm
        · exact Or.inr hxy.symm
      dsimp only [L] at hyL
      rw [if_pos hyadj] at hyL
      exact (Finset.mem_erase.mp hyL).1.symm
  · by_cases hyab : y = a ∨ y = b
    · rw [if_neg hxab, if_pos hyab]
      have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨fun h => hxab (Or.inr h),
        Finset.mem_erase.mpr ⟨fun h => hxab (Or.inl h), hx⟩⟩
      have hxL := hc'_L x hxS'
      have hxadj : G.Adj x a ∨ G.Adj x b := by
        rcases hyab with rfl | rfl
        · exact Or.inl hxy
        · exact Or.inr hxy
      dsimp only [L] at hxL
      rw [if_pos hxadj] at hxL
      exact (Finset.mem_erase.mp hxL).1
    · rw [if_neg hxab, if_neg hyab]
      have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨fun h => hxab (Or.inr h),
        Finset.mem_erase.mpr ⟨fun h => hxab (Or.inl h), hx⟩⟩
      have hyS' : y ∈ S' := Finset.mem_erase.mpr ⟨fun h => hyab (Or.inr h),
        Finset.mem_erase.mpr ⟨fun h => hyab (Or.inl h), hy⟩⟩
      exact hc'_prop x hxS' y hyS' hxy

private def IsCutComp {V : Type*} [DecidableEq V] (G : SimpleGraph V) (H : Finset V) (c : V) (C : Finset V) : Prop :=
  c ∈ H ∧ C ⊆ H.erase c ∧ C.Nonempty ∧ C ≠ H.erase c ∧
    ∀ u ∈ C, ∀ v ∈ H.erase c, G.Adj u v → v ∈ C

private lemma comp_reach_in_erase_of_minimal {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {H : Finset V} (_hconn : ConnOn G H) {U : Finset V} {c : V} {C : Finset V}
    (hC : IsCutComp G H c C) (hCU : C ⊆ U)
    (hmin : ∀ c' C', IsCutComp G H c' C' → C' ⊆ U → C.card ≤ C'.card)
    {a : V} (ha : a ∈ C) :
    ∀ u ∈ C.erase a, ReachIn G (insert c (C.erase a)) u c := by
  classical
  intro u hu
  let D : Finset V := (H.erase a).filter (fun x => ReachIn G (H.erase a) u x)
  have huC : u ∈ C := (Finset.mem_erase.mp hu).2
  have hua : u ≠ a := (Finset.mem_erase.mp hu).1
  have huH : u ∈ H := (Finset.mem_erase.mp (hC.2.1 huC)).2
  have haH : a ∈ H := (Finset.mem_erase.mp (hC.2.1 ha)).2
  have hac : a ≠ c := (Finset.mem_erase.mp (hC.2.1 ha)).1
  have hcHa : c ∈ H.erase a := Finset.mem_erase.mpr ⟨Ne.symm hac, hC.1⟩
  have hreach_in_ins : ∀ x, ReachIn G (H.erase a) u x →
      c ∉ D → x ∈ C.erase a := by
    intro x hrx
    induction hrx with
    | refl => exact fun _ => hu
    | tail hprev hstep ih =>
      rename_i y z
      intro hcnotD
      have hyC : y ∈ C.erase a := ih hcnotD
      have hzHa : z ∈ H.erase a := hstep.2.1
      have hzc : z ≠ c := fun h => hcnotD (Finset.mem_filter.mpr ⟨hcHa,
        h ▸ Relation.ReflTransGen.tail hprev hstep⟩)
      have hzHc : z ∈ H.erase c := Finset.mem_erase.mpr ⟨hzc, (Finset.mem_erase.mp hzHa).2⟩
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzHa).1,
        hC.2.2.2.2 y (Finset.mem_erase.mp hyC).2 z hzHc hstep.2.2⟩
  have hcD : c ∈ D := by
    by_contra hcnotD
    have hD_sub : D ⊆ C.erase a := fun x hx =>
      hreach_in_ins x (Finset.mem_filter.mp hx).2 hcnotD
    have hD_ne : D.Nonempty := ⟨u, Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hua, huH⟩, Relation.ReflTransGen.refl⟩⟩
    have hD_neq : D ≠ H.erase a := fun h => hcnotD (h.symm ▸ hcHa)
    have hD_closed : ∀ x ∈ D, ∀ y ∈ H.erase a, G.Adj x y → y ∈ D := by
      intro x hx y hy hxy
      obtain ⟨hxHa, hrux⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hy, Relation.ReflTransGen.tail hrux ⟨hxHa, hy, hxy⟩⟩
    have hD_sub_Ha : D ⊆ H.erase a := fun x hx =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hD_sub hx)).1,
        (Finset.mem_erase.mp (hC.2.1 (Finset.mem_erase.mp (hD_sub hx)).2)).2⟩
    have hD_cut : IsCutComp G H a D := ⟨haH, hD_sub_Ha, hD_ne, hD_neq, hD_closed⟩
    have hle := hmin a D hD_cut (hD_sub.trans ((Finset.erase_subset a C).trans hCU))
    have hlt : D.card < C.card := lt_of_le_of_lt (Finset.card_le_card hD_sub) (Finset.card_erase_lt_of_mem ha)
    omega
  have hru_c : ReachIn G (H.erase a) u c := (Finset.mem_filter.mp hcD).2
  have hreach_or : ∀ x, ReachIn G (H.erase a) u x →
      ReachIn G (insert c (C.erase a)) u c ∨ (x ∈ C.erase a ∧ ReachIn G (insert c (C.erase a)) u x) := by
    intro x hrx
    induction hrx with
    | refl => exact Or.inr ⟨hu, Relation.ReflTransGen.refl⟩
    | @tail y z _ hstep ih =>
      rcases ih with hdone | ⟨hyC, hruy⟩
      · exact Or.inl hdone
      · by_cases hzc : z = c
        · subst hzc
          exact Or.inl (Relation.ReflTransGen.tail hruy
            ⟨Finset.mem_insert_of_mem hyC, Finset.mem_insert_self _ _, hstep.2.2⟩)
        · have hzHa : z ∈ H.erase a := hstep.2.1
          have hzHc : z ∈ H.erase c := Finset.mem_erase.mpr ⟨hzc, (Finset.mem_erase.mp hzHa).2⟩
          have hzC : z ∈ C.erase a :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzHa).1,
              hC.2.2.2.2 y (Finset.mem_erase.mp hyC).2 z hzHc hstep.2.2⟩
          exact Or.inr ⟨hzC, Relation.ReflTransGen.tail hruy
            ⟨Finset.mem_insert_of_mem hyC, Finset.mem_insert_of_mem hzC, hstep.2.2⟩⟩
  rcases hreach_or c hru_c with hdone | ⟨hcC, _⟩
  · exact hdone
  · exact False.elim ((Finset.mem_erase.mp (hC.2.1 (Finset.mem_erase.mp hcC).2)).1 rfl)

private lemma two_disjoint_min_cut_comps {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {H : Finset V} (hconn : ConnOn G H) (hnot2 : ¬ ∀ x ∈ H, ConnOn G (H.erase x)) :
    ∃ (c₁ : V) (C₁ : Finset V) (c₂ : V) (C₂ : Finset V),
      IsCutComp G H c₁ C₁ ∧ IsCutComp G H c₂ C₂ ∧ Disjoint C₁ C₂ ∧
      c₁ ∉ C₂ ∧ c₂ ∉ C₁ ∧
      (∀ a ∈ C₁, ∀ u ∈ C₁.erase a, ReachIn G (insert c₁ (C₁.erase a)) u c₁) ∧
      (∀ b ∈ C₂, ∀ u ∈ C₂.erase b, ReachIn G (insert c₂ (C₂.erase b)) u c₂) ∧
      ConnOn G (H \ (C₁ ∪ C₂)) := by
  classical
  have hex_cut : ∃ p : V × Finset V, IsCutComp G H p.1 p.2 := by
    have hnot : ∃ c ∈ H, ¬ ConnOn G (H.erase c) := by
      by_contra h
      exact hnot2 fun x hx => by
        by_contra hn
        exact h ⟨x, hx, hn⟩
    obtain ⟨c, hcH, hnc⟩ := hnot
    have hex_pair : ∃ u ∈ H.erase c, ∃ v ∈ H.erase c, ¬ ReachIn G (H.erase c) u v := by
      by_contra h
      exact hnc fun u hu v hv => by
        by_contra hnr
        exact h ⟨u, hu, v, hv, hnr⟩
    obtain ⟨u, hu, v, hv, huv⟩ := hex_pair
    let C := (H.erase c).filter (fun x => ReachIn G (H.erase c) u x)
    refine ⟨(c, C), hcH, Finset.filter_subset _ _, ⟨u, Finset.mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩⟩,
      fun h => huv (Finset.mem_filter.mp (h.symm ▸ hv)).2, fun x hx y hy hxy =>
        Finset.mem_filter.mpr ⟨hy, Relation.ReflTransGen.tail (Finset.mem_filter.mp hx).2
          ⟨(Finset.mem_filter.mp hx).1, hy, hxy⟩⟩⟩
  let All1 : Finset (V × Finset V) := (H ×ˢ H.powerset).filter (fun p => IsCutComp G H p.1 p.2)
  have hAll1_ne : All1.Nonempty := by
    obtain ⟨⟨c, C⟩, hC⟩ := hex_cut
    exact ⟨(c, C), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hC.1, Finset.mem_powerset.mpr (hC.2.1.trans (Finset.erase_subset _ _))⟩, hC⟩⟩
  obtain ⟨⟨c₁, C₁⟩, h1_mem, h1_min⟩ := Finset.exists_min_image All1 (fun p => p.2.card) hAll1_ne
  have hC₁ : IsCutComp G H c₁ C₁ := (Finset.mem_filter.mp h1_mem).2
  let U : Finset V := (H.erase c₁) \ C₁
  have hU_cut : IsCutComp G H c₁ U := by
    refine ⟨hC₁.1, Finset.sdiff_subset, ?_, ?_, ?_⟩
    · by_contra hne
      have hemp := Finset.not_nonempty_iff_eq_empty.mp hne
      apply hC₁.2.2.2.1
      apply Finset.Subset.antisymm hC₁.2.1
      intro x hx
      by_contra hxC
      exact Finset.notMem_empty x (hemp ▸ Finset.mem_sdiff.mpr ⟨hx, hxC⟩)
    · intro hEq
      obtain ⟨u, hu⟩ := hC₁.2.2.1
      have : u ∈ U := hEq.symm ▸ hC₁.2.1 hu
      exact (Finset.mem_sdiff.mp this).2 hu
    · intro u hu v hv huv
      refine Finset.mem_sdiff.mpr ⟨hv, fun hvC => ?_⟩
      exact (Finset.mem_sdiff.mp hu).2 (hC₁.2.2.2.2 v hvC u (Finset.mem_sdiff.mp hu).1 huv.symm)
  let All2 : Finset (V × Finset V) :=
    (H ×ˢ H.powerset).filter (fun p => IsCutComp G H p.1 p.2 ∧ p.2 ⊆ U)
  have hAll2_ne : All2.Nonempty :=
    ⟨(c₁, U), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hU_cut.1, Finset.mem_powerset.mpr (hU_cut.2.1.trans (Finset.erase_subset _ _))⟩, hU_cut, Finset.Subset.refl _⟩⟩
  obtain ⟨⟨c₂, C₂⟩, h2_mem, h2_min⟩ := Finset.exists_min_image All2 (fun p => p.2.card) hAll2_ne
  obtain ⟨hC₂, hC₂U⟩ := (Finset.mem_filter.mp h2_mem).2
  have hdisj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp (hC₂U hx2)).2 hx1
  have hc₁_not : c₁ ∉ C₂ := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hC₂U h)).1).1 rfl
  have hc₂_not : c₂ ∉ C₁ := by
    intro hc₂C₁
    obtain ⟨w, hwC₂⟩ := hC₂.2.2.1
    have hwH : w ∈ H := (Finset.mem_erase.mp (hC₂.2.1 hwC₂)).2
    have hreach : ReachIn G H w c₂ := hconn w hwH c₂ hC₂.1
    have hstep : ∃ u ∈ C₂, ∃ v ∈ H \ C₂, G.Adj u v := by
      have hc₂_not_C₂ : c₂ ∉ C₂ := fun h => (Finset.mem_erase.mp (hC₂.2.1 h)).1 rfl
      have haux : ∀ x ∈ H, ReachIn G H w x → x ∉ C₂ → ∃ u ∈ C₂, ∃ v ∈ H \ C₂, G.Adj u v := by
        intro x _ hrx hxnot
        induction hrx with
        | refl => exact False.elim (hxnot hwC₂)
        | @tail y z _ hst ih =>
          by_cases hyC : y ∈ C₂
          · exact ⟨y, hyC, z, Finset.mem_sdiff.mpr ⟨hst.2.1, hxnot⟩, hst.2.2⟩
          · exact ih hst.1 hyC
      exact haux c₂ hC₂.1 hreach hc₂_not_C₂
    obtain ⟨u, huC₂, v, hv, huv⟩ := hstep
    have hv_eq_c₂ : v = c₂ := by
      by_contra hne
      have hvHc₂ : v ∈ H.erase c₂ := Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp hv).1⟩
      exact (Finset.mem_sdiff.mp hv).2 (hC₂.2.2.2.2 u huC₂ v hvHc₂ huv)
    rw [hv_eq_c₂] at huv
    have huHc₁ : u ∈ H.erase c₁ := (Finset.mem_sdiff.mp (hC₂U huC₂)).1
    have huC₁ : u ∈ C₁ := hC₁.2.2.2.2 c₂ hc₂C₁ u huHc₁ huv.symm
    exact Finset.disjoint_left.mp hdisj huC₁ huC₂
  have hmin1 : ∀ c' C', IsCutComp G H c' C' → C' ⊆ H → C₁.card ≤ C'.card := by
    intro c' C' hC' hsub
    exact h1_min (c', C') (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hC'.1, Finset.mem_powerset.mpr hsub⟩, hC'⟩)
  have hmin2 : ∀ c' C', IsCutComp G H c' C' → C' ⊆ U → C₂.card ≤ C'.card := by
    intro c' C' hC' hsub
    exact h2_min (c', C') (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hC'.1, Finset.mem_powerset.mpr (hsub.trans (Finset.sdiff_subset.trans (Finset.erase_subset _ _)))⟩,
      hC', hsub⟩)
  let M : Finset V := H \ (C₁ ∪ C₂)
  have hc₁M : c₁ ∈ M := Finset.mem_sdiff.mpr ⟨hC₁.1, fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact (Finset.mem_erase.mp (hC₁.2.1 h1)).1 rfl
    · exact hc₁_not h2⟩
  have hc₂M : c₂ ∈ M := Finset.mem_sdiff.mpr ⟨hC₂.1, fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hc₂_not h1
    · exact (Finset.mem_erase.mp (hC₂.2.1 h2)).1 rfl⟩
  have hM_reach : ∀ x ∈ M, ReachIn G M c₁ x := by
    have hinv : ∀ x ∈ H, ReachIn G H c₁ x →
        (x ∈ M → ReachIn G M c₁ x) ∧ (x ∈ C₂ → ReachIn G M c₁ c₂) := by
      intro x _ hrx
      induction hrx with
      | refl =>
        exact ⟨fun _ => Relation.ReflTransGen.refl, fun h => False.elim (hc₁_not h)⟩
      | @tail y z _ hst ih =>
        have ihy := ih hst.1
        constructor
        · intro hzM
          by_cases hyM : y ∈ M
          · exact Relation.ReflTransGen.tail (ihy.1 hyM) ⟨hyM, hzM, hst.2.2⟩
          · have hyU : y ∈ C₁ ∪ C₂ := by
              by_contra hnot
              exact hyM (Finset.mem_sdiff.mpr ⟨hst.1, hnot⟩)
            rcases Finset.mem_union.mp hyU with hy1 | hy2
            · have hzc₁ : z = c₁ := by
                by_contra hne
                have hzHc₁ : z ∈ H.erase c₁ := Finset.mem_erase.mpr ⟨hne, hst.2.1⟩
                have hzC₁ : z ∈ C₁ := hC₁.2.2.2.2 y hy1 z hzHc₁ hst.2.2
                exact (Finset.mem_sdiff.mp hzM).2 (Finset.mem_union_left _ hzC₁)
              rw [hzc₁]
              exact Relation.ReflTransGen.refl
            · have hzc₂ : z = c₂ := by
                by_contra hne
                have hzHc₂ : z ∈ H.erase c₂ := Finset.mem_erase.mpr ⟨hne, hst.2.1⟩
                have hzC₂ : z ∈ C₂ := hC₂.2.2.2.2 y hy2 z hzHc₂ hst.2.2
                exact (Finset.mem_sdiff.mp hzM).2 (Finset.mem_union_right _ hzC₂)
              rw [hzc₂]
              exact ihy.2 hy2
        · intro hz2
          by_cases hy2 : y ∈ C₂
          · exact ihy.2 hy2
          · have hyc₂ : y = c₂ := by
              by_contra hne
              have hyHc₂ : y ∈ H.erase c₂ := Finset.mem_erase.mpr ⟨hne, hst.1⟩
              exact hy2 (hC₂.2.2.2.2 z hz2 y hyHc₂ hst.2.2.symm)
            rw [hyc₂] at ihy
            exact ihy.1 hc₂M
    intro x hxM
    exact (hinv x (Finset.mem_sdiff.mp hxM).1 (hconn c₁ hC₁.1 x (Finset.mem_sdiff.mp hxM).1)).1 hxM
  have hM_conn : ConnOn G M := fun x hx y hy =>
    Relation.ReflTransGen.trans (reachIn_symm (hM_reach x hx)) (hM_reach y hy)
  exact ⟨c₁, C₁, c₂, C₂, hC₁, hC₂, hdisj, hc₁_not, hc₂_not,
    fun a ha => comp_reach_in_erase_of_minimal G hconn hC₁ (hC₁.2.1.trans (Finset.erase_subset _ _)) hmin1 ha,
    fun b hb => comp_reach_in_erase_of_minimal G hconn hC₂ hC₂U hmin2 hb,
    hM_conn⟩

private lemma brooks_finset {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) :
    ∀ (m : ℕ) (S : Finset V), S.card = m →
      (∀ v ∈ S, (S.filter (G.Adj v)).card ≤ k) →
      (¬ ∃ c : V → Fin k, ProperOn G S c) →
      ∃ C : Finset V, C ⊆ S ∧ G.IsNClique (k + 1) C := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    classical
    intro S hm hdeg hncol
    have hSne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h] at hncol
      exact hncol ⟨fun _ => ⟨0, by omega⟩, fun u hu => False.elim (Finset.notMem_empty u hu)⟩
    have hsub_col : ∀ T : Finset V, T ⊂ S →
        (∃ c : V → Fin k, ProperOn G T c) ∨ (∃ C : Finset V, C ⊆ S ∧ G.IsNClique (k + 1) C) := by
      intro T hTS
      by_cases hT : ∃ c : V → Fin k, ProperOn G T c
      · exact Or.inl hT
      · have hTdeg : ∀ v ∈ T, (T.filter (G.Adj v)).card ≤ k := fun v hv =>
          (Finset.card_le_card fun x hx => Finset.mem_filter.mpr
            ⟨hTS.subset (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩).trans
            (hdeg v (hTS.subset hv))
        obtain ⟨C, hCT, hCclq⟩ := ih T.card (hm ▸ Finset.card_lt_card hTS) T rfl hTdeg hT
        exact Or.inr ⟨C, hCT.trans hTS.subset, hCclq⟩
    -- Step 1: Connectedness of S
    by_cases hconn : ConnOn G S
    · -- Step 2: k-regularity of S
      by_cases hreg : ∀ v ∈ S, (S.filter (G.Adj v)).card = k
      · -- Step 3: 2-connectedness of S
        by_cases h2conn : ∀ x ∈ S, ConnOn G (S.erase x)
        · -- Step 4: Clique check
          by_cases hclq : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b
          · refine ⟨S, Finset.Subset.refl _, ?_⟩
            rw [SimpleGraph.isNClique_iff]
            refine ⟨fun a ha b hb hne => hclq a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hne, ?_⟩
            obtain ⟨v₀, hv₀⟩ := hSne
            have hfilt : S.filter (G.Adj v₀) = S.erase v₀ := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨hx, hxv⟩
                exact ⟨(G.ne_of_adj hxv).symm, hx⟩
              · rintro ⟨hne, hx⟩
                exact ⟨hx, hclq v₀ hv₀ x hx (Ne.symm hne)⟩
            have h1 := hreg v₀ hv₀
            rw [hfilt, Finset.card_erase_of_mem hv₀] at h1
            have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
            omega
          · -- Step 5: Find a good cherry (a, b, r) and color S
            exfalso
            by_cases hex2 : ∃ x ∈ S, ∀ y ∈ S.erase x, ConnOn G ((S.erase x).erase y)
            · obtain ⟨x, hxS, hx2⟩ := hex2
              -- Since S is connected, k-regular, and not a clique, x has a neighbor r with a neighbor b non-adj to x
              let Bx : Finset V := insert x (S.filter (G.Adj x))
              have hBx_sub : Bx ⊆ S := Finset.insert_subset hxS (Finset.filter_subset _ _)
              have hBx_card : Bx.card = k + 1 := by
                rw [Finset.card_insert_of_notMem (fun h => G.ne_of_adj (Finset.mem_filter.mp h).2 rfl), hreg x hxS]
              have hBx_ne : Bx ≠ S := by
                intro hEq
                apply hclq
                intro a ha b hb hab
                have haBx : a ∈ Bx := hEq.symm ▸ ha
                have hcard_er : (S.erase a).card = k := by
                  rw [Finset.card_erase_of_mem ha, ← hEq, hBx_card]
                  omega
                have hsub : S.filter (G.Adj a) ⊆ S.erase a := fun z hz =>
                  Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hz).2).symm,
                    (Finset.mem_filter.mp hz).1⟩
                have hfeq : S.filter (G.Adj a) = S.erase a :=
                  Finset.eq_of_subset_of_card_le hsub (by rw [hreg a ha, hcard_er])
                have hb_er : b ∈ S.filter (G.Adj a) := hfeq.symm ▸ Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
                exact (Finset.mem_filter.mp hb_er).2
              have hout_ne : (S \ Bx).Nonempty := by
                by_contra h
                have hemp := Finset.not_nonempty_iff_eq_empty.mp h
                exact hBx_ne (Finset.Subset.antisymm hBx_sub fun z hz => by
                  by_contra hzB
                  exact Finset.notMem_empty z (hemp ▸ Finset.mem_sdiff.mpr ⟨hz, hzB⟩))
              obtain ⟨z₀, hz₀⟩ := hout_ne
              have hrxz : ReachIn G S x z₀ := hconn x hxS z₀ (Finset.mem_sdiff.mp hz₀).1
              have hex_edge : ∃ r ∈ Bx, ∃ b ∈ S \ Bx, G.Adj r b := by
                have haux : ∀ y ∈ S, ReachIn G S x y → y ∉ Bx → ∃ r ∈ Bx, ∃ b ∈ S \ Bx, G.Adj r b := by
                  intro y _ hry hynot
                  induction hry with
                  | refl => exact False.elim (hynot (Finset.mem_insert_self _ _))
                  | @tail u w _ hst ih =>
                    by_cases huB : u ∈ Bx
                    · exact ⟨u, huB, w, Finset.mem_sdiff.mpr ⟨hst.2.1, hynot⟩, hst.2.2⟩
                    · exact ih hst.1 huB
                exact haux z₀ (Finset.mem_sdiff.mp hz₀).1 hrxz (Finset.mem_sdiff.mp hz₀).2
              obtain ⟨r, hrBx, b, hbOut, hrb⟩ := hex_edge
              have hbS : b ∈ S := (Finset.mem_sdiff.mp hbOut).1
              have hbnotBx : b ∉ Bx := (Finset.mem_sdiff.mp hbOut).2
              have hbx : b ≠ x := fun h => hbnotBx (h ▸ Finset.mem_insert_self _ _)
              have hnxb : ¬ G.Adj x b := fun h => hbnotBx (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hbS, h⟩))
              have hrx : r ≠ x := fun h => hnxb (h ▸ hrb)
              have hrN : r ∈ S.filter (G.Adj x) := (Finset.mem_insert.mp hrBx).resolve_left hrx
              have hrS : r ∈ S := (Finset.mem_filter.mp hrN).1
              have hxr : G.Adj x r := (Finset.mem_filter.mp hrN).2
              have hconn_xb : ConnOn G ((S.erase x).erase b) :=
                hx2 b (Finset.mem_erase.mpr ⟨hbx, hbS⟩)
              exact hncol (cherry_color_on G (by omega) hdeg hxS hbS hrS (Ne.symm hbx) hxr hrb.symm hnxb hconn_xb)
            · -- Every S.erase r has a cut-vertex!
              obtain ⟨r, hrS⟩ := hSne
              let H : Finset V := S.erase r
              have hHconn : ConnOn G H := h2conn r hrS
              have hHnot2 : ¬ ∀ y ∈ H, ConnOn G (H.erase y) := fun h => hex2 ⟨r, hrS, h⟩
              obtain ⟨c₁, C₁, c₂, C₂, hC₁, hC₂, hdisj, hc₁_not, hc₂_not, hreach1, hreach2, hM_conn⟩ :=
                two_disjoint_min_cut_comps G hHconn hHnot2
              have hhas_nbr : ∀ c C, IsCutComp G H c C → ∃ a ∈ C, G.Adj r a := by
                intro c C hC
                by_contra hno
                have hcS : c ∈ S := (Finset.mem_erase.mp hC.1).2
                have hcr : c ≠ r := (Finset.mem_erase.mp hC.1).1
                obtain ⟨u, huC⟩ := hC.2.2.1
                have huS : u ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp (hC.2.1 huC)).2).2
                have huc : u ≠ c := (Finset.mem_erase.mp (hC.2.1 huC)).1
                have hrSc : ReachIn G (S.erase c) u r :=
                  h2conn c hcS u (Finset.mem_erase.mpr ⟨huc, huS⟩) r (Finset.mem_erase.mpr ⟨Ne.symm hcr, hrS⟩)
                have hstay : ∀ x ∈ S.erase c, ReachIn G (S.erase c) u x → x ∈ C := by
                  intro x _ hrx
                  induction hrx with
                  | refl => exact huC
                  | @tail y z _ hst ih =>
                    have hyC : y ∈ C := ih hst.1
                    have hzr : z ≠ r := fun h => hno ⟨y, hyC, h ▸ hst.2.2.symm⟩
                    have hzHc : z ∈ H.erase c := Finset.mem_erase.mpr
                      ⟨(Finset.mem_erase.mp hst.2.1).1, Finset.mem_erase.mpr ⟨hzr, (Finset.mem_erase.mp hst.2.1).2⟩⟩
                    exact hC.2.2.2.2 y hyC z hzHc hst.2.2
                have hrC : r ∈ C := hstay r (Finset.mem_erase.mpr ⟨Ne.symm hcr, hrS⟩) hrSc
                exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hC.2.1 hrC)).2).1 rfl
              obtain ⟨a, haC₁, hra⟩ := hhas_nbr c₁ C₁ hC₁
              obtain ⟨b, hbC₂, hrb⟩ := hhas_nbr c₂ C₂ hC₂
              have haH : a ∈ H := (Finset.mem_erase.mp (hC₁.2.1 haC₁)).2
              have hbH : b ∈ H := (Finset.mem_erase.mp (hC₂.2.1 hbC₂)).2
              have haS : a ∈ S := (Finset.mem_erase.mp haH).2
              have hbS : b ∈ S := (Finset.mem_erase.mp hbH).2
              have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj haC₁ (h ▸ hbC₂)
              have hnab : ¬ G.Adj a b := by
                intro h
                have hbHc₁ : b ∈ H.erase c₁ :=
                  Finset.mem_erase.mpr ⟨fun heq => hc₁_not (heq ▸ hbC₂), hbH⟩
                exact Finset.disjoint_left.mp hdisj (hC₁.2.2.2.2 a haC₁ b hbHc₁ h) hbC₂
              -- Show (S.erase a).erase b is connected
              let T : Finset V := (S.erase a).erase b
              let M : Finset V := H \ (C₁ ∪ C₂)
              have hc₁M : c₁ ∈ M := Finset.mem_sdiff.mpr ⟨hC₁.1, fun h => by
                rcases Finset.mem_union.mp h with h1 | h2
                · exact (Finset.mem_erase.mp (hC₁.2.1 h1)).1 rfl
                · exact hc₁_not h2⟩
              have hc₂M : c₂ ∈ M := Finset.mem_sdiff.mpr ⟨hC₂.1, fun h => by
                rcases Finset.mem_union.mp h with h1 | h2
                · exact hc₂_not h1
                · exact (Finset.mem_erase.mp (hC₂.2.1 h2)).1 rfl⟩
              have hM_sub : M ⊆ T := by
                intro x hxM
                have hxH : x ∈ H := (Finset.mem_sdiff.mp hxM).1
                have hxnot : x ∉ C₁ ∪ C₂ := (Finset.mem_sdiff.mp hxM).2
                exact Finset.mem_erase.mpr ⟨fun h => hxnot (Finset.mem_union_right _ (h ▸ hbC₂)),
                  Finset.mem_erase.mpr ⟨fun h => hxnot (Finset.mem_union_left _ (h ▸ haC₁)),
                    (Finset.mem_erase.mp hxH).2⟩⟩
              have hC1_sub : insert c₁ (C₁.erase a) ⊆ T := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx1
                · exact hM_sub hc₁M
                · have hxC₁ : x ∈ C₁ := (Finset.mem_erase.mp hx1).2
                  exact Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisj hxC₁ (h ▸ hbC₂),
                    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx1).1,
                      (Finset.mem_erase.mp (Finset.mem_erase.mp (hC₁.2.1 hxC₁)).2).2⟩⟩
              have hC2_sub : insert c₂ (C₂.erase b) ⊆ T := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx2
                · exact hM_sub hc₂M
                · have hxC₂ : x ∈ C₂ := (Finset.mem_erase.mp hx2).2
                  exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx2).1,
                    Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisj (h ▸ haC₁) hxC₂,
                      (Finset.mem_erase.mp (Finset.mem_erase.mp (hC₂.2.1 hxC₂)).2).2⟩⟩
              have hH_to_c1 : ∀ x ∈ T, x ≠ r → ReachIn G T x c₁ := by
                intro x hxT hxr
                have hxH : x ∈ H := Finset.mem_erase.mpr ⟨hxr, (Finset.mem_erase.mp (Finset.mem_erase.mp hxT).2).2⟩
                have hxb : x ≠ b := (Finset.mem_erase.mp hxT).1
                have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hxT).2).1
                by_cases hx1 : x ∈ C₁
                · exact reachIn_mono hC1_sub (hreach1 a haC₁ x (Finset.mem_erase.mpr ⟨hxa, hx1⟩))
                · by_cases hx2 : x ∈ C₂
                  · have h1 := reachIn_mono hC2_sub (hreach2 b hbC₂ x (Finset.mem_erase.mpr ⟨hxb, hx2⟩))
                    have h2 := reachIn_mono hM_sub (hM_conn c₂ hc₂M c₁ hc₁M)
                    exact Relation.ReflTransGen.trans h1 h2
                  · have hxM : x ∈ M := Finset.mem_sdiff.mpr ⟨hxH, fun h => by
                      rcases Finset.mem_union.mp h with h1 | h2
                      · exact hx1 h1
                      · exact hx2 h2⟩
                    exact reachIn_mono hM_sub (hM_conn x hxM c₁ hc₁M)
              have hr_third : ∃ w ∈ T, w ≠ r ∧ G.Adj r w := by
                have hcard_er : (((S.filter (G.Adj r)).erase a).erase b).card = k - 2 := by
                  have ha_in : a ∈ S.filter (G.Adj r) := Finset.mem_filter.mpr ⟨haS, hra⟩
                  have hb_in : b ∈ (S.filter (G.Adj r)).erase a :=
                    Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_filter.mpr ⟨hbS, hrb⟩⟩
                  rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem ha_in, hreg r hrS]
                  omega
                have hpos : 0 < (((S.filter (G.Adj r)).erase a).erase b).card := by omega
                obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
                have hwb : w ≠ b := (Finset.mem_erase.mp hw).1
                have hwa : w ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
                have hwf := Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
                exact ⟨w, Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwa, hwf.1⟩⟩,
                  (G.ne_of_adj hwf.2).symm, hwf.2⟩
              obtain ⟨w, hwT, hwr, hrw⟩ := hr_third
              have hrT : r ∈ T := Finset.mem_erase.mpr ⟨G.ne_of_adj hrb,
                Finset.mem_erase.mpr ⟨G.ne_of_adj hra, hrS⟩⟩
              have hr_to_c1 : ReachIn G T r c₁ :=
                Relation.ReflTransGen.head ⟨hrT, hwT, hrw⟩ (hH_to_c1 w hwT hwr)
              have hT_conn : ConnOn G T := by
                intro x hxT y hyT
                have hxc : ReachIn G T x c₁ := if hxr : x = r then hxr ▸ hr_to_c1 else hH_to_c1 x hxT hxr
                have hyc : ReachIn G T y c₁ := if hyr : y = r then hyr ▸ hr_to_c1 else hH_to_c1 y hyT hyr
                exact Relation.ReflTransGen.trans hxc (reachIn_symm hyc)
              exact hncol (cherry_color_on G (by omega) hdeg haS hbS hrS hab hra.symm hrb.symm hnab hT_conn)
        · -- S is NOT 2-connected: glue colorings across a cut-vertex x
          have hex_cut : ∃ x ∈ S, ¬ ConnOn G (S.erase x) := by
            by_contra h
            exact h2conn fun x hx => by
              by_contra hn
              exact h ⟨x, hx, hn⟩
          obtain ⟨x, hxS, hnc⟩ := hex_cut
          have hex_pair : ∃ u ∈ S.erase x, ∃ v ∈ S.erase x, ¬ ReachIn G (S.erase x) u v := by
            by_contra h
            exact hnc fun u hu v hv => by
              by_contra hnr
              exact h ⟨u, hu, v, hv, hnr⟩
          obtain ⟨u, hu, v, hv, huv⟩ := hex_pair
          let C₁ : Finset V := (S.erase x).filter (fun z => ReachIn G (S.erase x) u z)
          let C₂ : Finset V := (S.erase x) \ C₁
          let T₁ : Finset V := insert x C₁
          let T₂ : Finset V := insert x C₂
          have hT1_ssub : T₁ ⊂ S := by
            refine Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.insert_subset hxS ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), ?_⟩
            intro hEq
            have hvT1 : v ∈ T₁ := hEq.symm ▸ (Finset.mem_erase.mp hv).2
            rcases Finset.mem_insert.mp hvT1 with hvx | hvC1
            · exact (Finset.mem_erase.mp hv).1 hvx
            · exact huv (Finset.mem_filter.mp hvC1).2
          have hT2_ssub : T₂ ⊂ S := by
            refine Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.insert_subset hxS (Finset.sdiff_subset.trans (Finset.erase_subset _ _)), ?_⟩
            intro hEq
            have huT2 : u ∈ T₂ := hEq.symm ▸ (Finset.mem_erase.mp hu).2
            rcases Finset.mem_insert.mp huT2 with hux | huC2
            · exact (Finset.mem_erase.mp hu).1 hux
            · exact (Finset.mem_sdiff.mp huC2).2 (Finset.mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩)
          rcases hsub_col T₁ hT1_ssub with ⟨c₁, hc₁⟩ | hclq
          · rcases hsub_col T₂ hT2_ssub with ⟨c₂, hc₂⟩ | hclq
            · exfalso
              let σ : Equiv.Perm (Fin k) := Equiv.swap (c₂ x) (c₁ x)
              let c : V → Fin k := fun z => if z ∈ T₁ then c₁ z else σ (c₂ z)
              apply hncol
              refine ⟨c, fun a ha b hb hab => ?_⟩
              have hno_cross : ∀ p ∈ C₁, ∀ q ∈ C₂, ¬ G.Adj p q := by
                intro p hp q hq hpq
                exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr
                  ⟨(Finset.mem_sdiff.mp hq).1, Relation.ReflTransGen.tail (Finset.mem_filter.mp hp).2
                    ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_sdiff.mp hq).1, hpq⟩⟩)
              have hnotT1 : ∀ z ∈ S, z ∉ T₁ → z ∈ C₂ := fun z hz hnot =>
                Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
                  ⟨fun h => hnot (h ▸ Finset.mem_insert_self _ _), hz⟩,
                  fun h => hnot (Finset.mem_insert_of_mem h)⟩
              dsimp only [c]
              by_cases ha1 : a ∈ T₁ <;> by_cases hb1 : b ∈ T₁
              · rw [if_pos ha1, if_pos hb1]
                exact hc₁ a ha1 b hb1 hab
              · rw [if_pos ha1, if_neg hb1]
                have hbC2 : b ∈ C₂ := hnotT1 b hb hb1
                rcases Finset.mem_insert.mp ha1 with rfl | haC1
                · have : c₁ a = σ (c₂ a) := by simp [σ]
                  rw [this]
                  exact σ.injective.ne (hc₂ a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hbC2) hab)
                · exact False.elim (hno_cross a haC1 b hbC2 hab)
              · rw [if_neg ha1, if_pos hb1]
                have haC2 : a ∈ C₂ := hnotT1 a ha ha1
                rcases Finset.mem_insert.mp hb1 with rfl | hbC1
                · have : c₁ b = σ (c₂ b) := by simp [σ]
                  rw [this]
                  exact σ.injective.ne (hc₂ a (Finset.mem_insert_of_mem haC2) b (Finset.mem_insert_self _ _) hab)
                · exact False.elim (hno_cross b hbC1 a haC2 hab.symm)
              · rw [if_neg ha1, if_neg hb1]
                exact σ.injective.ne (hc₂ a (Finset.mem_insert_of_mem (hnotT1 a ha ha1))
                  b (Finset.mem_insert_of_mem (hnotT1 b hb hb1)) hab)
            · exact hclq
          · exact hclq
      · -- Not k-regular: greedy color from a vertex of degree < k
        exfalso
        have hex_lt : ∃ r ∈ S, (S.filter (G.Adj r)).card < k := by
          by_contra h
          exact hreg fun v hv => le_antisymm (hdeg v hv) (by
            by_contra hlt
            exact h ⟨v, hv, lt_of_not_ge hlt⟩)
        obtain ⟨r, hrS, hrl⟩ := hex_lt
        obtain ⟨c, _, hc⟩ := greedy_color_on G S.card S r (fun _ => Finset.univ) rfl hrS hconn
          (fun v hv _ => by rw [Finset.card_univ, Fintype.card_fin]; exact hdeg v hv)
          (by rw [Finset.card_univ, Fintype.card_fin]; exact hrl)
        exact hncol ⟨c, hc⟩
    · -- S is disconnected: color components independently
      have hex_pair : ∃ u ∈ S, ∃ v ∈ S, ¬ ReachIn G S u v := by
        by_contra h
        exact hconn fun u hu v hv => by
          by_contra hnr
          exact h ⟨u, hu, v, hv, hnr⟩
      obtain ⟨u, huS, v, hvS, huv⟩ := hex_pair
      let T₁ : Finset V := S.filter (fun z => ReachIn G S u z)
      let T₂ : Finset V := S \ T₁
      have hT1_ssub : T₁ ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun hEq => huv (Finset.mem_filter.mp (hEq.symm ▸ hvS)).2⟩
      have hT2_ssub : T₂ ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun hEq =>
          (Finset.mem_sdiff.mp (hEq.symm ▸ huS)).2 (Finset.mem_filter.mpr ⟨huS, Relation.ReflTransGen.refl⟩)⟩
      rcases hsub_col T₁ hT1_ssub with ⟨c₁, hc₁⟩ | hclq
      · rcases hsub_col T₂ hT2_ssub with ⟨c₂, hc₂⟩ | hclq
        · exfalso
          let c : V → Fin k := fun z => if z ∈ T₁ then c₁ z else c₂ z
          apply hncol
          refine ⟨c, fun a ha b hb hab => ?_⟩
          dsimp only [c]
          by_cases ha1 : a ∈ T₁ <;> by_cases hb1 : b ∈ T₁
          · rw [if_pos ha1, if_pos hb1]
            exact hc₁ a ha1 b hb1 hab
          · exact False.elim (hb1 (Finset.mem_filter.mpr
              ⟨hb, Relation.ReflTransGen.tail (Finset.mem_filter.mp ha1).2 ⟨ha, hb, hab⟩⟩))
          · exact False.elim (ha1 (Finset.mem_filter.mpr
              ⟨ha, Relation.ReflTransGen.tail (Finset.mem_filter.mp hb1).2 ⟨hb, ha, hab.symm⟩⟩))
          · rw [if_neg ha1, if_neg hb1]
            exact hc₂ a (Finset.mem_sdiff.mpr ⟨ha, ha1⟩) b (Finset.mem_sdiff.mpr ⟨hb, hb1⟩) hab
        · exact hclq
      · exact hclq

theorem OMA.solution : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H1_R1.H1 := by
  classical
  intro V _ _ G _ hdeg hncol
  have hdeg_univ : ∀ v ∈ (Finset.univ : Finset V), (Finset.univ.filter (G.Adj v)).card ≤ 5 := by
    intro v _
    have heq : Finset.univ.filter (G.Adj v) = G.neighborFinset v := by
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg v
  have hncol_univ : ¬ ∃ c : V → Fin 5, ProperOn G Finset.univ c := by
    rintro ⟨c, hc⟩
    exact hncol ⟨SimpleGraph.Coloring.mk c fun h => hc _ (Finset.mem_univ _) _ (Finset.mem_univ _) h⟩
  obtain ⟨C, _, hCclq⟩ := brooks_finset G (k := 5) (by decide) Finset.univ.card Finset.univ rfl hdeg_univ hncol_univ
  exact ⟨C, hCclq⟩
