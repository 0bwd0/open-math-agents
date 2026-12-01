import OMAReductions.R_opg_strong_edge_colouring_conjecture_R2_H2_R1_H4_R1
import Mathlib

/-!
Strong edge colouring of cubic graphs of girth at least six: the graph step.

Credit: @mht77

This proves step `H1` of `opg-strong-edge-colouring-conjecture.R2.H2.R1.H4.R1`: let `G` be a
finite graph in which every vertex has degree `0` or `3`, with no triangle, no cycle of length
`4` and no closed walk of length `5`; if every graph of maximum degree at most `3` with fewer
edges has a strong edge-colouring with `10` colours, and the list statement on cycles holds for
every length `n ≥ 6`, then `G` has a strong edge-colouring with `10` colours.

If `G` has no edge there is nothing to colour. Otherwise `G` is not a forest (the end of a
longest path would have degree `1`), so it has a shortest cycle `v`, of length `n = girth ≥ 6`,
indexed by `ZMod n`. Comparing with shorter cycles shows that `v` has no chord, that the third
neighbours `u i` of the `v i` lie off the cycle and are distinct, and that `u i`, `u j` are
adjacent only when `n = 6` and `j = i + 3`. The edges at the cycle are removed, the auxiliary
edges `u 0 u 2` and `u 1 u 3` are added, and the smaller graph is coloured by the induction
hypothesis. With `P i` the colours at `u i`, `F i` the colours within distance one of `u i`, and
`g₁`, `g₂` the colours of the auxiliary edges, the list statement colours the cycle edges and
the pendant edges; two of these edges conflict in `G` only as listed in the list statement,
which is checked by ring identities in `ZMod n`.

Literature. The step is part of the theorem of L. D. Andersen (1992) and of P. Horák, H. Qing,
W. T. Trotter, Induced matchings in cubic graphs, J. Graph Theory 17 (1993); the second paper
was consulted (Cases 4 and 5 of its proof use the same shortest cycle and the same two auxiliary
edges), Andersen's paper is cited as there. The toolkit (strong colourings of all pairs, the
graph `cut G S`, the colour sets `A`, `B`, `FB`, the extension lemma `bridge`, and `join` for
auxiliary edges) is copied from the proofs of the steps `H1` and `H2` of
`opg-strong-edge-colouring-conjecture.R2.H2.R1`. The shortest cycle is taken from Mathlib
(`SimpleGraph.exists_girth_eq_length`, `SimpleGraph.cycleGraph_isContained_iff`).
-/

namespace OMA.SE

open OMA.S_opg_strong_edge_colouring_conjecture

variable {V : Type}

/-- Two edges are in conflict: they share a vertex or are joined by an edge. -/
def Conf (G : SimpleGraph V) (e f : Sym2 V) : Prop :=
  ∃ x ∈ e, ∃ y ∈ f, x = y ∨ G.Adj x y

lemma Conf.symm {G : SimpleGraph V} {e f : Sym2 V} (h : Conf G e f) : Conf G f e := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨y, hy, x, hx, hxy.imp Eq.symm SimpleGraph.Adj.symm⟩

/-- A colouring of all pairs that is a strong edge-colouring on the edges of `G`. -/
def Strong (G : SimpleGraph V) (c : Sym2 V → Fin 10) : Prop :=
  ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f → Conf G e f → c e ≠ c f

lemma exists_of_strong {G : SimpleGraph V} {c : Sym2 V → Fin 10} (h : Strong G c) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  refine ⟨fun e => c e, fun e f hef hc x hx y hy => ?_⟩
  by_contra hcon
  refine h e e.2 f f.2 (fun h' => hef (Subtype.ext h')) ⟨x, hx, y, hy, ?_⟩ hc
  by_contra h'
  exact hcon ⟨fun h1 => h' (Or.inl h1), fun h2 => h' (Or.inr h2)⟩

lemma strong_of_exists {G : SimpleGraph V}
    (h : ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c) :
    ∃ c : Sym2 V → Fin 10, Strong G c := by
  classical
  obtain ⟨c, hc⟩ := h
  refine ⟨fun e => if h : e ∈ G.edgeSet then c ⟨e, h⟩ else 0, ?_⟩
  rintro e he f hf hef ⟨x, hx, y, hy, hxy⟩ heq
  simp only [he, hf, dif_pos] at heq
  have := hc ⟨e, he⟩ ⟨f, hf⟩ (fun h => hef (congrArg Subtype.val h)) heq x hx y hy
  rcases hxy with h | h
  · exact this.1 h
  · exact this.2 h

lemma Strong.mono {G H : SimpleGraph V} {c : Sym2 V → Fin 10}
    (h : ∀ a b, H.Adj a b → G.Adj a b) (hc : Strong G c) : Strong H c := by
  have hsub : ∀ e : Sym2 V, e ∈ H.edgeSet → e ∈ G.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | _ a b => exact h a b
  rintro e he f hf hef ⟨x, hx, y, hy, hxy⟩
  exact hc e (hsub e he) f (hsub f hf) hef ⟨x, hx, y, hy, hxy.imp id (h x y)⟩

/-- `G` without the edges that meet `S`. -/
def cut (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∉ S ∧ b ∉ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩


variable [Fintype V]

lemma degree_le_of_le (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : ∀ a b, H.Adj a b → G.Adj a b) (w : V) : H.degree w ≤ G.degree w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun x hx => ?_
  rw [SimpleGraph.mem_neighborFinset] at hx ⊢
  exact h _ _ hx

/-- If `G'` consists of edges of `cut G S` and of pairs in `X`, and `R` is a larger set of
edges of `G` that meet `S`, then `G'` has fewer edges than `G`. -/
lemma card_lt (G G' : SimpleGraph V) (S : Finset V) (R X : Finset (Sym2 V))
    (hR : ∀ e ∈ R, e ∈ G.edgeSet ∧ ∃ x ∈ e, x ∈ S)
    (hG' : ∀ a b, G'.Adj a b → (cut G S).Adj a b ∨ s(a, b) ∈ X)
    (hlt : X.card < R.card) : Nat.card G'.edgeSet < Nat.card G.edgeSet := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  have hsub : G'.edgeSet ⊆ (G.edgeSet \ (R : Set (Sym2 V))) ∪ (X : Set (Sym2 V)) := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro h
      rcases hG' a b h with ⟨hab, ha, hb⟩ | hX
      · refine Or.inl ⟨hab, fun hmem => ?_⟩
        obtain ⟨x, hx, hxS⟩ := (hR _ hmem).2
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact ha hxS
        · exact hb hxS
      · exact Or.inr hX
  have hRsub : (R : Set (Sym2 V)) ⊆ G.edgeSet := fun e he => (hR e he).1
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 := Set.ncard_union_le (G.edgeSet \ (R : Set (Sym2 V))) (X : Set (Sym2 V))
  have h3 := Set.ncard_sdiff_add_ncard_of_subset hRsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at h2 h3
  omega

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
  (c : Sym2 V → Fin 10)

/-- The neighbours of `u` outside `S`. -/
def out (u : V) : Finset V := (G.neighborFinset u).filter (· ∉ S)

/-- The colours of the edges from `u` to its neighbours outside `S`. -/
def A (u : V) : Finset (Fin 10) := (out G S u).image fun z => c s(u, z)

/-- The colours of the edges of `cut G S` at the neighbours of `u` outside `S`. -/
def B (u : V) : Finset (Fin 10) := (out G S u).biUnion (A G S c)

/-- The set `B a ∪ B b` for the pair `ab`. -/
def FB : Sym2 V → Finset (Fin 10) :=
  Sym2.lift ⟨fun a b => B G S c a ∪ B G S c b, fun _ _ => Finset.union_comm _ _⟩

variable {G S c}

lemma mem_out {u z : V} : z ∈ out G S u ↔ G.Adj u z ∧ z ∉ S := by
  simp [out]

lemma A_card_le {u : V} : (A G S c u).card ≤ (out G S u).card := Finset.card_image_le

lemma out_card_le {u : V} : (out G S u).card ≤ G.degree u := Finset.card_filter_le _ _

lemma out_card_add_one_le {u v : V} (h : G.Adj u v) (hv : v ∈ S) :
    (out G S u).card + 1 ≤ G.degree u := by
  have hsub : out G S u ⊆ (G.neighborFinset u).erase v := by
    intro z hz
    rw [mem_out] at hz
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h' => hz.2 (h' ▸ hv), hz.1⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (by rw [SimpleGraph.mem_neighborFinset]; exact h),
    SimpleGraph.card_neighborFinset_eq_degree] at h1
  have h2 : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).2 ⟨v, h⟩
  omega

lemma B_card_le {u : V} (hdeg : ∀ x, G.degree x ≤ 3) :
    (B G S c u).card ≤ (out G S u).card * 3 := by
  calc (B G S c u).card ≤ ∑ z ∈ out G S u, (A G S c z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ out G S u, 3 :=
      Finset.sum_le_sum fun z _ => A_card_le.trans (out_card_le.trans (hdeg z))
    _ = (out G S u).card * 3 := by simp

lemma A_sub_B {u : V} (hu : u ∉ S) : A G S c u ⊆ B G S c u := by
  intro k hk
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hk
  have hz' := mem_out.1 hz
  refine Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_image.2 ⟨u, mem_out.2 ⟨hz'.1.symm, hu⟩, ?_⟩⟩
  rw [Sym2.eq_swap]

lemma A_sub_B_of_adj {u z : V} (h : G.Adj u z) (hz : z ∉ S) : A G S c z ⊆ B G S c u :=
  Finset.subset_biUnion_of_mem (A G S c) (mem_out.2 ⟨h, hz⟩)

/-- An edge of `G` that avoids `S` and is in conflict with `ab` has its colour in
`B a ∪ B b`. -/
lemma outside_colour {a b : V} {f : Sym2 V} (hf : f ∈ G.edgeSet) (hfS : ∀ y ∈ f, y ∉ S)
    (hconf : Conf G s(a, b) f) : c f ∈ B G S c a ∪ B G S c b := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hconf
  obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.1 hy
  have hyt : G.Adj y t := hf
  have hyS : y ∉ S := hfS y (Sym2.mem_mk_left _ _)
  have htS : t ∉ S := hfS t (Sym2.mem_mk_right _ _)
  have hmem : c s(y, t) ∈ B G S c x := by
    rcases hxy with rfl | hadj
    · exact A_sub_B hyS (Finset.mem_image.2 ⟨t, mem_out.2 ⟨hyt, htS⟩, rfl⟩)
    · exact A_sub_B_of_adj hadj hyS (Finset.mem_image.2 ⟨t, mem_out.2 ⟨hyt, htS⟩, rfl⟩)
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  · exact Finset.mem_union_left _ hmem
  · exact Finset.mem_union_right _ hmem

/-- Extension of a strong colouring of `cut G S` to `G` by a list of pairs (edge, colour). -/
theorem bridge (c' : Sym2 V → Fin 10) (hc' : Strong (cut G S) c')
    (l : List (Sym2 V × Fin 10))
    (hres : ∀ a b, G.Adj a b → a ∈ S → ∃ p ∈ l, p.1 = s(a, b))
    (h1 : ∀ p ∈ l, p.2 ∉ FB G S c' p.1)
    (h2 : l.Pairwise fun p q => p.2 = q.2 → p.1 = q.1 ∨ ¬ Conf G p.1 q.1) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  have hall : ∀ p ∈ l, ∀ q ∈ l, p.2 = q.2 → p.1 = q.1 ∨ ¬ Conf G p.1 q.1 := by
    refine List.Pairwise.forall_of_forall_of_flip (fun p _ _ => Or.inl rfl) h2 (h2.imp ?_)
    intro p q h heq
    rcases h heq.symm with h | h
    · exact Or.inl h.symm
    · exact Or.inr fun h' => h h'.symm
  have hres' : ∀ e ∈ G.edgeSet, (∃ x ∈ e, x ∈ S) → ∃ p ∈ l, p.1 = e := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      rintro hab ⟨x, hx, hxS⟩
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact hres _ _ hab hxS
      · obtain ⟨p, hp, hpe⟩ := hres _ _ (G.adj_symm hab) hxS
        exact ⟨p, hp, hpe.trans Sym2.eq_swap⟩
  have hnot : ∀ e ∈ G.edgeSet, (¬ ∃ x ∈ e, x ∈ S) → e ∈ (cut G S).edgeSet := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro hab hS
      exact ⟨hab, fun h => hS ⟨a, Sym2.mem_mk_left _ _, h⟩,
        fun h => hS ⟨b, Sym2.mem_mk_right _ _, h⟩⟩
  have hmix : ∀ e ∈ G.edgeSet, ∀ p ∈ l, p.1 = e → ∀ f ∈ G.edgeSet, (¬ ∃ x ∈ f, x ∈ S) →
      Conf G e f → p.2 ≠ c' f := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro _ p hp hpe f hf hfS hconf heq
      have := h1 p hp
      rw [hpe, heq] at this
      exact this (outside_colour hf (fun y hy hyS => hfS ⟨y, hy, hyS⟩) hconf)
  classical
  have hr : ∀ e : Sym2 V, ∀ h : ∃ p ∈ l, p.1 = e,
      Classical.choose h ∈ l ∧ (Classical.choose h).1 = e := fun e h => Classical.choose_spec h
  refine exists_of_strong (c := fun e => if (∃ x ∈ e, x ∈ S) then
    (if h : ∃ p ∈ l, p.1 = e then (Classical.choose h).2 else 0) else c' e) ?_
  intro e he f hf hef hconf
  by_cases hSe : ∃ x ∈ e, x ∈ S <;> by_cases hSf : ∃ x ∈ f, x ∈ S
  · have hpe := hres' e he hSe
    have hpf := hres' f hf hSf
    simp only [hSe, hSf, hpe, hpf, dif_pos, if_true]
    intro heq
    rcases hall _ (hr e hpe).1 _ (hr f hpf).1 heq with h | h
    · exact hef ((hr e hpe).2.symm.trans (h.trans (hr f hpf).2))
    · rw [(hr e hpe).2, (hr f hpf).2] at h
      exact h hconf
  · have hpe := hres' e he hSe
    simp only [hSe, hSf, hpe, dif_pos, if_true, if_false]
    exact hmix e he _ (hr e hpe).1 (hr e hpe).2 f hf hSf hconf
  · have hpf := hres' f hf hSf
    simp only [hSe, hSf, hpf, dif_pos, if_true, if_false]
    exact fun h => hmix f hf _ (hr f hpf).1 (hr f hpf).2 e he hSe hconf.symm h.symm
  · simp only [hSe, hSf, if_false]
    refine hc' e (hnot e he hSe) f (hnot f hf hSf) hef ?_
    obtain ⟨x, hx, y, hy, hxy⟩ := hconf
    refine ⟨x, hx, y, hy, hxy.imp id fun h => ⟨h, fun hxS => hSe ⟨x, hx, hxS⟩,
      fun hyS => hSf ⟨y, hy, hyS⟩⟩⟩

end OMA.SE

namespace OMA.SE

open OMA.S_opg_strong_edge_colouring_conjecture

variable {V : Type}

/-- `H` with the pair `pq` added as an edge (nothing is added when `p = q`). -/
def join (H : SimpleGraph V) (p q : V) : SimpleGraph V where
  Adj x y := H.Adj x y ∨ (x ≠ y ∧ ((x = p ∧ y = q) ∨ (x = q ∧ y = p)))
  symm := ⟨fun _ _ h => h.imp (fun h => h.symm)
    fun h => ⟨fun e => h.1 e.symm, h.2.symm.imp And.symm And.symm⟩⟩
  loopless := ⟨fun x h => h.elim (H.loopless.irrefl x) fun h => h.1 rfl⟩

lemma join_adj {H : SimpleGraph V} {p q x y : V} (h : (join H p q).Adj x y) :
    H.Adj x y ∨ s(x, y) = s(p, q) := by
  rcases h with h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Or.inl h
  · exact Or.inr rfl
  · exact Or.inr Sym2.eq_swap

variable [Fintype V]

/-- The induction hypothesis of the extension steps. -/
def IHP (G : SimpleGraph V) : Prop :=
  ∀ (W : Type) [Fintype W] (G' : SimpleGraph W) [DecidableRel G'.Adj],
    (∀ w : W, G'.degree w ≤ 3) → Nat.card G'.edgeSet < Nat.card G.edgeSet →
    ∃ c : G'.edgeSet → Fin 10, IsStrongEdgeColouring G' c

variable [DecidableEq V]

lemma join_degree_le (H : SimpleGraph V) [DecidableRel H.Adj] (p q x : V)
    [DecidableRel (join H p q).Adj] : (join H p q).degree x ≤ H.degree x + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_le_card (t := insert (if x = q then p else q) (H.neighborFinset x))
    fun y hy => ?_).trans (Finset.card_insert_le _ _)
  rw [SimpleGraph.mem_neighborFinset] at hy
  rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  rcases hy with h | ⟨hxy, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact Or.inr h
  · left
    rw [if_neg fun e => hxy (e.trans h2.symm)]
    exact h2
  · left
    rw [if_pos h1]
    exact h2

lemma join_degree_of_ne (H : SimpleGraph V) [DecidableRel H.Adj] {p q x : V}
    [DecidableRel (join H p q).Adj] (hp : x ≠ p) (hq : x ≠ q) :
    (join H p q).degree x ≤ H.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun y hy => ?_
  rw [SimpleGraph.mem_neighborFinset] at hy ⊢
  rcases hy with h | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
  · exact h
  · exact absurd h1 hp
  · exact absurd h1 hq

lemma join_degree (H : SimpleGraph V) [DecidableRel H.Adj] {p q : V}
    [DecidableRel (join H p q).Adj] (hH : ∀ x, H.degree x ≤ 3) (hp : H.degree p ≤ 2)
    (hq : H.degree q ≤ 2) (x : V) : (join H p q).degree x ≤ 3 := by
  by_cases h : x = p ∨ x = q
  · have := join_degree_le H p q x
    rcases h with rfl | rfl <;> omega
  · push Not at h
    exact (join_degree_of_ne H h.1 h.2).trans (hH x)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}

lemma third {a b c : V} (hd : G.degree a = 3) (hb : G.Adj a b) (hc : G.Adj a c) (hbc : b ≠ c) :
    ∃ d, G.Adj a d ∧ d ≠ b ∧ d ≠ c ∧ ∀ z, G.Adj a z → z = b ∨ z = c ∨ z = d := by
  have hcard : (((G.neighborFinset a).erase b).erase c).card = 1 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem,
      SimpleGraph.card_neighborFinset_eq_degree, hd]
    all_goals simp [hb, hc, hbc.symm]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.1 hcard
  have hdm : d ∈ ((G.neighborFinset a).erase b).erase c := hd ▸ Finset.mem_singleton_self d
  simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hdm
  refine ⟨d, hdm.2.2, hdm.2.1, hdm.1, fun z hz => ?_⟩
  by_cases h1 : z = b
  · exact Or.inl h1
  by_cases h2 : z = c
  · exact Or.inr (Or.inl h2)
  have : z ∈ ((G.neighborFinset a).erase b).erase c := by simp [h1, h2, hz]
  rw [hd, Finset.mem_singleton] at this
  exact Or.inr (Or.inr this)

lemma cut_degree_le [DecidableRel (cut G S).Adj] (x : V) : (cut G S).degree x ≤ (out G S x).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun y hy => ?_
  rw [SimpleGraph.mem_neighborFinset] at hy
  exact mem_out.2 ⟨hy.1, hy.2.2⟩

lemma cut_degree_le' [DecidableRel (cut G S).Adj] (x : V) : (cut G S).degree x ≤ G.degree x :=
  degree_le_of_le G (cut G S) (fun _ _ h => h.1) x

lemma colour_of (IH : IHP G) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : ∀ x, H.degree x ≤ 3) (R X : Finset (Sym2 V))
    (hR : ∀ e ∈ R, e ∈ G.edgeSet ∧ ∃ x ∈ e, x ∈ S)
    (hHX : ∀ x y, H.Adj x y → (cut G S).Adj x y ∨ s(x, y) ∈ X) (hlt : X.card < R.card) :
    ∃ col : Sym2 V → Fin 10, Strong H col :=
  strong_of_exists (IH V H hH (card_lt G H S R X hR hHX hlt))

lemma FB_mk (col : Sym2 V → Fin 10) (a b : V) :
    FB G S col s(a, b) = B G S col a ∪ B G S col b := rfl

lemma B_sub_A {col : Sym2 V → Fin 10} {v u : V} (h : ∀ z, G.Adj v z → z ∉ S → z = u) :
    B G S col v ⊆ A G S col u := by
  intro k hk
  obtain ⟨z, hz, hkz⟩ := Finset.mem_biUnion.1 hk
  obtain ⟨h1, h2⟩ := mem_out.1 hz
  rwa [h z h1 h2] at hkz

lemma pend_sub {col : Sym2 V → Fin 10} {v u : V} (hout : ∀ z, G.Adj v z → z ∉ S → z = u)
    (hu : u ∉ S) : FB G S col s(v, u) ⊆ B G S col u := by
  rw [FB_mk]
  exact Finset.union_subset ((B_sub_A hout).trans (A_sub_B hu)) subset_rfl

lemma cyc_sub {col : Sym2 V → Fin 10} {v w v' w' : V}
    (hv : ∀ z, G.Adj v z → z ∉ S → z = v') (hw : ∀ z, G.Adj w z → z ∉ S → z = w') :
    FB G S col s(v, w) ⊆ A G S col v' ∪ A G S col w' := by
  rw [FB_mk]
  exact Finset.union_subset_union (B_sub_A hv) (B_sub_A hw)
lemma pend_out (hdeg : ∀ x, G.degree x ≤ 3) {u v : V} (h : G.Adj u v) (hv : v ∈ S) :
    (out G S u).card ≤ 2 := by
  have := out_card_add_one_le h hv
  have := hdeg u
  omega

/-- The colour of an auxiliary edge `pq` of a graph containing `cut G S` avoids `B p`. -/
lemma aux_notin {H : SimpleGraph V} {col : Sym2 V → Fin 10}
    (hH : ∀ x y, (cut G S).Adj x y → H.Adj x y) (hc : Strong H col) {p q : V}
    (hpq : H.Adj p q) (hn : ¬ G.Adj p q) (hp : p ∉ S) : col s(p, q) ∉ B G S col p := by
  intro hk
  obtain ⟨z, hz, hk⟩ := Finset.mem_biUnion.1 hk
  obtain ⟨t, ht, hzt⟩ := Finset.mem_image.1 hk
  obtain ⟨hpz, hzS⟩ := mem_out.1 hz
  obtain ⟨hzt', htS⟩ := mem_out.1 ht
  refine hc s(z, t) (hH _ _ ⟨hzt', hzS, htS⟩) s(p, q) hpq (fun he => hn ?_)
    ⟨z, Sym2.mem_mk_left _ _, p, Sym2.mem_mk_left _ _, Or.inr (hH _ _ ⟨hpz.symm, hzS, hp⟩)⟩ hzt
  have : s(z, t) ∈ G.edgeSet := hzt'
  rw [he] at this
  exact this

lemma aux_notin' {H : SimpleGraph V} {col : Sym2 V → Fin 10}
    (hH : ∀ x y, (cut G S).Adj x y → H.Adj x y) (hc : Strong H col) {p q : V}
    (hpq : H.Adj p q) (hn : ¬ G.Adj p q) (hq : q ∉ S) : col s(p, q) ∉ B G S col q := by
  rw [Sym2.eq_swap]
  exact aux_notin hH hc hpq.symm (fun h => hn h.symm) hq


end OMA.SE

namespace OMA.SE4

open OMA.SE

variable {V : Type}

lemma natCast_inj {n i j : ℕ} (hi : i < n) (hj : j < n) (h : (i : ZMod n) = j) : i = j := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

lemma zne {n : ℕ} (i j : ℕ) (hi : i < n) (hj : j < n) (h : i ≠ j) : (i : ZMod n) ≠ j :=
  fun e => h (natCast_inj hi hj e)

/-- A closed walk `w 0, …, w (m - 1)` through distinct vertices bounds the girth. -/
lemma girth_le_of {G : SimpleGraph V} (m : ℕ) (hm : 3 ≤ m) (w : ℕ → V)
    (hinj : ∀ i j, i < m → j < m → w i = w j → i = j)
    (hadj : ∀ i, i + 1 < m → G.Adj (w i) (w (i + 1)))
    (hlast : G.Adj (w (m - 1)) (w 0)) : G.girth ≤ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have key : ∀ a b : Fin (k + 3), ((a - b : Fin (k + 3)) : ℕ) = 1 → G.Adj (w a) (w b) := by
    intro a b h
    have ha := a.isLt
    have hb := b.isLt
    rcases le_or_gt b a with hle | hlt
    · rw [Fin.coe_sub_iff_le.2 hle] at h
      have e : (a : ℕ) = b + 1 := by omega
      rw [e]
      exact (hadj b (by omega)).symm
    · rw [Fin.coe_sub_iff_lt.2 hlt] at h
      have e1 : (a : ℕ) = 0 := by omega
      have e2 : (b : ℕ) = k + 3 - 1 := by omega
      rw [e1, e2]
      exact hlast.symm
  have hc : SimpleGraph.IsContained (SimpleGraph.cycleGraph (k + 3)) G :=
    ⟨⟨⟨fun i => w i, fun {a b} h =>
      (SimpleGraph.cycleGraph_adj'.1 h).elim (key a b) fun h => (key b a h).symm⟩,
      fun a b h => Fin.ext (hinj _ _ a.isLt b.isLt h)⟩⟩
  obtain ⟨x, p, hp, hlen⟩ := (SimpleGraph.cycleGraph_isContained_iff (G := G) (by omega)).1 hc
  exact hlen ▸ SimpleGraph.girth_le_length hp

lemma not_acyclic [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ v, G.degree v = 0 ∨ G.degree v = 3) {a b : V} (hab : G.Adj a b) :
    ¬ G.IsAcyclic := by
  intro hac
  have : Nonempty V := ⟨a⟩
  obtain ⟨x, y, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hnil : ¬ p.Nil := by
    intro hn
    have h1 := hmax _ _ (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil) (by simp [hab.ne])
    rw [SimpleGraph.Walk.length_eq_zero_iff.2 hn] at h1
    simp at h1
  have hall : ∀ z, G.Adj x z → z = p.snd := by
    intro z hz
    refine hac.eq_snd_of_adj_start hp hz ?_
    by_contra hns
    have h1 := hmax _ _ (SimpleGraph.Walk.cons hz.symm p) (hp.cons hns)
    simp at h1
  have hd : G.degree x = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one]
    refine ⟨p.snd, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun z hz => hall z ?_⟩⟩
    · rw [SimpleGraph.mem_neighborFinset]
      exact p.adj_snd hnil
    · rwa [SimpleGraph.mem_neighborFinset] at hz
  rcases hreg x with h | h <;> omega

/-- Every cycle of `G` given by a map `w : ℕ → V` has length at least `n`. -/
def Short (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ m, 3 ≤ m → ∀ w : ℕ → V, (∀ i j, i < m → j < m → w i = w j → i = j) →
    (∀ i, i + 1 < m → G.Adj (w i) (w (i + 1))) → G.Adj (w (m - 1)) (w 0) → n ≤ m

/-- A shortest cycle `v` of length `n ≥ 6` with its pendant vertices `u`. -/
structure CycData (G : SimpleGraph V) (n : ℕ) (v u : ZMod n → V) : Prop where
  six : 6 ≤ n
  inj : Function.Injective v
  adj : ∀ i, G.Adj (v i) (v (i + 1))
  pend : ∀ i, G.Adj (v i) (u i)
  nb : ∀ i z, G.Adj (v i) z → z = v (i + 1) ∨ z = v (i - 1) ∨ z = u i
  vv : ∀ a b, G.Adj (v a) (v b) → b = a + 1 ∨ a = b + 1
  uv : ∀ a b, u a ≠ v b
  uinj : ∀ a b, u a = u b → a = b
  vu : ∀ a b, G.Adj (v a) (u b) → a = b
  uu : ∀ a b, G.Adj (u a) (u b) → n = 6 ∧ b = a + 3

section cyc

variable {G : SimpleGraph V} {n : ℕ} [NeZero n] {v u : ZMod n → V}

omit [NeZero n] in
lemma arc (hmin : Short G n) (hv : Function.Injective v) (hadj : ∀ i, G.Adj (v i) (v (i + 1)))
    (a : ZMod n) (d m : ℕ) (hd : d < n) (hm : 3 ≤ m) (w : ℕ → V)
    (hw : ∀ k, k ≤ d → w k = v (a + k))
    (hout : ∀ k, d < k → k < m → ∀ j, w k ≠ v j)
    (htinj : ∀ k l, d < k → k < m → d < l → l < m → w k = w l → k = l)
    (hadjt : ∀ k, d ≤ k → k + 1 < m → G.Adj (w k) (w (k + 1)))
    (hlast : G.Adj (w (m - 1)) (w 0)) : n ≤ m := by
  refine hmin m hm w (fun i j hi hj h => ?_) (fun i hi => ?_) hlast
  · rcases le_or_gt i d with hid | hid <;> rcases le_or_gt j d with hjd | hjd
    · rw [hw i hid, hw j hjd] at h
      exact natCast_inj (by omega) (by omega) (add_left_cancel (hv h))
    · rw [hw i hid] at h
      exact absurd h.symm (hout j hjd hj _)
    · rw [hw j hjd] at h
      exact absurd h (hout i hid hi _)
    · exact htinj i j hid hi hjd hj h
  · rcases lt_or_ge i d with hid | hid
    · rw [hw i hid.le, hw (i + 1) (by omega), Nat.cast_succ, ← add_assoc]
      exact hadj _
    · exact hadjt i hid hi

lemma val_split (a b : ZMod n) : b = a + ((b - a).val : ZMod n) := by
  rw [ZMod.natCast_zmod_val]
  ring

omit [NeZero n] in
lemma other_side {d : ℕ} (hd : d ≤ n) {a b : ZMod n} (h : b = a + d) :
    a = b + ((n - d : ℕ) : ZMod n) := by
  rw [Nat.cast_sub hd, ZMod.natCast_self, h]
  ring

lemma chord (hmin : Short G n) (hv : Function.Injective v)
    (hadj : ∀ i, G.Adj (v i) (v (i + 1))) {a b : ZMod n} (h : G.Adj (v a) (v b)) :
    b = a + 1 ∨ a = b + 1 := by
  obtain ⟨d, hdn, hb⟩ : ∃ d, d < n ∧ b = a + (d : ZMod n) :=
    ⟨_, ZMod.val_lt _, val_split a b⟩
  have core : ¬ (2 ≤ d ∧ d + 2 ≤ n) := by
    rintro ⟨h1, h2⟩
    have := arc hmin hv hadj a d (d + 1) hdn (by omega) (fun k => v (a + k))
      (fun k _ => rfl) (fun k h1 h2 => absurd h2 (by omega))
      (fun k l h1 h2 _ _ _ => absurd h2 (by omega)) (fun k h1 h2 => absurd h2 (by omega))
      (by
        simp only [Nat.add_sub_cancel, Nat.cast_zero, add_zero]
        rw [← hb]
        exact h.symm)
    omega
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · rw [Nat.cast_zero, add_zero] at hb
      subst hb
      exact (G.loopless.irrefl _ h).elim
    · left
      rw [hb, Nat.cast_one]
  · right
    have h1 : n - d = 1 := by omega
    rw [other_side hdn.le hb, h1, Nat.cast_one]

omit [NeZero n] in
lemma u_two (hmin : Short G n) (hv : Function.Injective v)
    (hadj : ∀ i, G.Adj (v i) (v (i + 1))) (hpend : ∀ i, G.Adj (v i) (u i))
    (huv : ∀ a b, u a ≠ v b) (a : ZMod n) (d : ℕ) (h1 : 1 ≤ d) (h2 : d + 2 < n)
    (h : u a = u (a + d)) : False := by
  have := arc hmin hv hadj a d (d + 2) (by omega) (by omega)
    (fun k => if k ≤ d then v (a + k) else u a) (fun k hk => if_pos hk)
    (fun k h1 _ j => by
      rw [if_neg (show ¬ k ≤ d by omega)]
      exact huv a j)
    (fun k l h1 h2 h3 h4 _ => by omega)
    (fun k h1 h2 => by
      rw [show k = d by omega]
      split_ifs <;> first | omega | (rw [h]; exact hpend _))
    (by
      split_ifs <;> first | omega | simpa using (hpend a).symm)
  omega

omit [NeZero n] in
lemma u_three (hmin : Short G n) (hv : Function.Injective v)
    (hadj : ∀ i, G.Adj (v i) (v (i + 1))) (hpend : ∀ i, G.Adj (v i) (u i))
    (huv : ∀ a b, u a ≠ v b) (huinj : ∀ a b, u a = u b → a = b) (a : ZMod n) (d : ℕ)
    (h1 : 1 ≤ d) (h2 : d + 3 < n) (h : G.Adj (u a) (u (a + d))) : False := by
  have hd0 : ((d : ℕ) : ZMod n) ≠ ((0 : ℕ) : ZMod n) := zne d 0 (by omega) (by omega) (by omega)
  have hne : u (a + d) ≠ u a := fun e => hd0 (by
    have := huinj _ _ e
    rw [Nat.cast_zero]
    linear_combination this)
  have := arc hmin hv hadj a d (d + 3) (by omega) (by omega)
    (fun k => if k ≤ d then v (a + k) else if k = d + 1 then u (a + d) else u a)
    (fun k hk => if_pos hk)
    (fun k h1 _ j => by
      split_ifs <;> first | omega | exact huv _ j)
    (fun k l h1 h2 h3 h4 he => by
      by_contra hkl
      split_ifs at he <;> first | omega | exact hne he | exact hne he.symm)
    (fun k h1 h2 => by
      rcases (show k = d ∨ k = d + 1 by omega) with hk | hk <;> rw [hk] <;>
        split_ifs <;> first | omega | exact hpend _ | exact h.symm)
    (by
      split_ifs <;> first | omega | simpa using (hpend a).symm)
  omega

end cyc

lemma exists_cyc [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ v, G.degree v = 0 ∨ G.degree v = 3)
    (h3c : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (h4c : ¬ ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)
    (h5c : ¬ ∃ a b c d e : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a)
    {x y : V} (hxy : G.Adj x y) :
    ∃ (n : ℕ) (_ : NeZero n) (v u : ZMod n → V), CycData G n v u := by
  have hna := not_acyclic hreg hxy
  obtain ⟨z, w, hw, hg⟩ := SimpleGraph.exists_girth_eq_length.2 hna
  have h3 := SimpleGraph.three_le_girth hna
  obtain ⟨f⟩ := (SimpleGraph.cycleGraph_isContained_iff (G := G) (by omega)).2
    ⟨z, w, hw, hg.symm⟩
  have hmin : Short G G.girth := fun m hm w hinj hadj hlast => girth_le_of m hm w hinj hadj hlast
  generalize G.girth = n at f hmin h3
  have h6 : 6 ≤ n := by
    by_contra hlt
    rcases (show n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl
    · exact h3c ⟨f.toHom 0, f.toHom 1, f.toHom 2, f.toHom.map_adj (by decide),
        f.toHom.map_adj (by decide), f.toHom.map_adj (by decide)⟩
    · exact h4c ⟨f.toHom 0, f.toHom 1, f.toHom 2, f.toHom 3, f.injective'.ne (by decide),
        f.injective'.ne (by decide), f.toHom.map_adj (by decide), f.toHom.map_adj (by decide),
        f.toHom.map_adj (by decide), f.toHom.map_adj (by decide)⟩
    · exact h5c ⟨f.toHom 0, f.toHom 1, f.toHom 2, f.toHom 3, f.toHom 4,
        f.toHom.map_adj (by decide), f.toHom.map_adj (by decide), f.toHom.map_adj (by decide),
        f.toHom.map_adj (by decide), f.toHom.map_adj (by decide)⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  let v : ZMod (k + 6) → V := fun i => f.toHom i
  have hv : Function.Injective v := f.injective'
  have hadj : ∀ i, G.Adj (v i) (v (i + 1)) := by
    intro i
    have e : ((i + 1 : ZMod (k + 6)) - i : ZMod (k + 6)) = 1 := by ring
    exact f.toHom.map_adj (Or.inr e)
  have h2ne : (2 : ZMod (k + 6)) ≠ 0 := by
    have := zne (n := k + 6) 2 0 (by omega) (by omega) (by omega)
    exact_mod_cast this
  have hnn : ∀ i : ZMod (k + 6), v (i + 1) ≠ v (i - 1) := fun i e => h2ne (by
    have := hv e
    linear_combination this)
  have hdeg3 : ∀ i, G.degree (v i) = 3 := fun i => (hreg _).resolve_left fun h0 => by
    have := (G.degree_pos_iff_exists_adj (v i)).2 ⟨_, hadj i⟩
    omega
  have hthird : ∀ i, ∃ d, G.Adj (v i) d ∧ d ≠ v (i + 1) ∧ d ≠ v (i - 1) ∧
      ∀ z, G.Adj (v i) z → z = v (i + 1) ∨ z = v (i - 1) ∨ z = d := fun i => by
    classical
    refine third (hdeg3 i) (hadj i) ?_ (hnn i)
    have := hadj (i - 1)
    rw [sub_add_cancel] at this
    exact this.symm
  choose u hpend hn1 hn2 hnb using hthird
  have hvv : ∀ a b, G.Adj (v a) (v b) → b = a + 1 ∨ a = b + 1 :=
    fun a b h => chord hmin hv hadj h
  have huv : ∀ a b, u a ≠ v b := by
    intro a b e
    have h : G.Adj (v a) (v b) := by
      rw [← e]
      exact hpend a
    rcases hvv a b h with h | h
    · exact hn1 a (by rw [e, h])
    · exact hn2 a (by rw [e, h, add_sub_cancel_right])
  have huinj : ∀ a b, u a = u b → a = b := by
    intro a b e
    by_contra hab
    obtain ⟨d, hdn, hb⟩ : ∃ d, d < k + 6 ∧ b = a + (d : ZMod (k + 6)) :=
      ⟨_, ZMod.val_lt _, val_split a b⟩
    have hd1 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | h
      · rw [Nat.cast_zero, add_zero] at hb
        exact absurd hb.symm hab
      · exact h
    rcases Nat.lt_or_ge (d + 2) (k + 6) with hlt | hge
    · exact u_two hmin hv hadj hpend huv a d hd1 hlt (by rw [← hb]; exact e)
    · exact u_two hmin hv hadj hpend huv b (k + 6 - d) (by omega) (by omega)
        (by rw [← other_side hdn.le hb]; exact e.symm)
  have hvu : ∀ a b, G.Adj (v a) (u b) → a = b := by
    intro a b h
    rcases hnb a _ h with e | e | e
    · exact absurd e (huv _ _)
    · exact absurd e (huv _ _)
    · exact (huinj _ _ e).symm
  have huu : ∀ a b, G.Adj (u a) (u b) → k + 6 = 6 ∧ b = a + 3 := by
    intro a b h
    obtain ⟨d, hdn, hb⟩ : ∃ d, d < k + 6 ∧ b = a + (d : ZMod (k + 6)) :=
      ⟨_, ZMod.val_lt _, val_split a b⟩
    have hd1 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | h'
      · rw [Nat.cast_zero, add_zero] at hb
        subst hb
        exact (G.loopless.irrefl _ h).elim
      · exact h'
    rcases Nat.lt_or_ge (d + 3) (k + 6) with hlt | hge
    · exact (u_three hmin hv hadj hpend huv huinj a d hd1 hlt (by rw [← hb]; exact h)).elim
    rcases Nat.lt_or_ge (k + 6 - d + 3) (k + 6) with hlt' | hge'
    · exact (u_three hmin hv hadj hpend huv huinj b (k + 6 - d) (by omega) hlt'
        (by rw [← other_side hdn.le hb]; exact h.symm)).elim
    refine ⟨by omega, ?_⟩
    rw [hb, show d = 3 by omega, Nat.cast_ofNat]
  exact ⟨k + 6, inferInstance, v, u, ⟨h6, hv, hadj, hpend, hnb, hvv, huv, huinj, hvu, huu⟩⟩

end OMA.SE4

namespace OMA.SE4

open OMA.SE OMA.S_opg_strong_edge_colouring_conjecture

variable {V : Type}

/-- The list statement on a cycle of length `n`, as assumed in `H1`. -/
def ListSt (n : ℕ) : Prop :=
  ∀ (P F : ZMod n → Finset (Fin 10)) (g₁ g₂ : Fin 10),
    (∀ i, P i ⊆ F i ∧ (P i).card ≤ 2 ∧ (F i).card ≤ 6) →
    Disjoint (P 0) (P 2) → g₁ ∉ F 0 ∪ F 2 → Disjoint (P 1) (P 3) → g₂ ∉ F 1 ∪ F 3 →
    ∃ ce cf : ZMod n → Fin 10,
      (∀ i, ce i ∉ P (i - 1) ∪ P i ∧ cf i ∉ F i ∧ ce i ≠ ce (i + 1) ∧ ce i ≠ ce (i + 2) ∧
        cf i ≠ cf (i + 1) ∧ ce i ≠ cf (i - 2) ∧ ce i ≠ cf (i - 1) ∧ ce i ≠ cf i ∧
        ce i ≠ cf (i + 1)) ∧
      (n = 6 → ∀ i, cf i ≠ cf (i + 3))

/-- The cut edges at the two ends of an auxiliary edge have different colours. -/
lemma aux_disj [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {H : SimpleGraph V} {col : Sym2 V → Fin 10}
    (hH : ∀ x y, (cut G S).Adj x y → H.Adj x y) (hc : Strong H col) {p q : V}
    (hpq : H.Adj p q) (hn : ¬ G.Adj p q) (hp : p ∉ S) (hq : q ∉ S) :
    Disjoint (A G S col p) (A G S col q) := by
  rw [Finset.disjoint_left]
  intro k hk hk'
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hk
  obtain ⟨t, ht, hzt⟩ := Finset.mem_image.1 hk'
  obtain ⟨hpz, hzS⟩ := mem_out.1 hz
  obtain ⟨hqt, htS⟩ := mem_out.1 ht
  by_cases he : s(q, t) = s(p, z)
  · rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact H.loopless.irrefl _ (h1 ▸ hpq)
    · exact hn (by rw [h1]; exact hpz)
  · exact hc s(q, t) (hH _ _ ⟨hqt, hq, htS⟩) s(p, z) (hH _ _ ⟨hpz, hp, hzS⟩) he
      ⟨q, Sym2.mem_mk_left _ _, p, Sym2.mem_mk_left _ _, Or.inr hpq.symm⟩ hzt

namespace CycData

variable {G : SimpleGraph V} {n : ℕ} {v u : ZMod n → V}

lemma vvn (h : CycData G n v u) (a b : ZMod n) (hab : v a = v b ∨ G.Adj (v a) (v b)) :
    b = a ∨ b = a + 1 ∨ a = b + 1 := by
  rcases hab with e | e
  · exact Or.inl (h.inj e).symm
  · exact Or.inr (h.vv a b e)

lemma vun (h : CycData G n v u) (a b : ZMod n) (hab : v a = u b ∨ G.Adj (v a) (u b)) :
    a = b := by
  rcases hab with e | e
  · exact absurd e.symm (h.uv b a)
  · exact h.vu a b e

lemma uvn (h : CycData G n v u) (a b : ZMod n) (hab : u a = v b ∨ G.Adj (u a) (v b)) :
    a = b := by
  rcases hab with e | e
  · exact absurd e (h.uv a b)
  · exact (h.vu b a e.symm).symm

lemma uun (h : CycData G n v u) (a b : ZMod n) (hab : u a = u b ∨ G.Adj (u a) (u b)) :
    b = a ∨ (n = 6 ∧ b = a + 3) := by
  rcases hab with e | e
  · exact Or.inl (h.uinj a b e).symm
  · exact Or.inr (h.uu a b e)

lemma key_ee (h : CycData G n v u) {i j : ZMod n}
    (hc : Conf G s(v (i - 1), v i) s(v (j - 1), v j)) :
    j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i = j + 1 ∨ i = j + 2 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hc
  rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl <;>
    rcases h.vvn _ _ hxy with e | e | e <;>
    first
    | exact Or.inl (by linear_combination e)
    | exact Or.inl (by linear_combination -e)
    | exact Or.inr (Or.inl (by linear_combination e))
    | exact Or.inr (Or.inl (by linear_combination -e))
    | exact Or.inr (Or.inr (Or.inl (by linear_combination e)))
    | exact Or.inr (Or.inr (Or.inl (by linear_combination -e)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination e))))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination -e))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (by linear_combination e))))

lemma key_ef (h : CycData G n v u) {i j : ZMod n}
    (hc : Conf G s(v (i - 1), v i) s(v j, u j)) :
    j = i - 2 ∨ j = i - 1 ∨ j = i ∨ j = i + 1 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hc
  rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl
  · rcases h.vvn _ _ hxy with e | e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl (by linear_combination e)))
    · exact Or.inl (by linear_combination -e)
  · exact Or.inr (Or.inl (h.vun _ _ hxy).symm)
  · rcases h.vvn _ _ hxy with e | e | e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
    · exact Or.inr (Or.inl (by linear_combination -e))
  · exact Or.inr (Or.inr (Or.inl (h.vun _ _ hxy).symm))

lemma key_ff (h : CycData G n v u) {i j : ZMod n}
    (hc : Conf G s(v i, u i) s(v j, u j)) :
    j = i ∨ j = i + 1 ∨ i = j + 1 ∨ (n = 6 ∧ j = i + 3) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hc
  rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl
  · rcases h.vvn _ _ hxy with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inl (h.vun _ _ hxy).symm
  · exact Or.inl (h.uvn _ _ hxy).symm
  · rcases h.uun _ _ hxy with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inr e))

end CycData

theorem colour [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    [NeZero n] {v u : ZMod n → V} (hdeg : ∀ x, G.degree x ≤ 3) (IH : IHP G)
    (h : CycData G n v u) (hlist : ListSt n) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  classical
  set S : Finset V := Finset.univ.image v with hSdef
  have hvS : ∀ i, v i ∈ S := fun i => Finset.mem_image_of_mem v (Finset.mem_univ i)
  have huS : ∀ i, u i ∉ S := fun i hm => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hm
    exact h.uv i j hj.symm
  have hout : ∀ i z, G.Adj (v i) z → z ∉ S → z = u i := fun i z hz hzS => by
    rcases h.nb i z hz with e | e | e
    · exact absurd (e ▸ hvS _) hzS
    · exact absurd (e ▸ hvS _) hzS
    · exact e
  have ho2 : ∀ i, (out G S (u i)).card ≤ 2 := fun i => pend_out hdeg (h.pend i).symm (hvS i)
  have h6 := h.six
  have zn : ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → u (i : ZMod n) ≠ u (j : ZMod n) :=
    fun i j hi hj hij e => zne i j (by omega) (by omega) hij (h.uinj _ _ e)
  have u02 : u 0 ≠ u 2 := by exact_mod_cast zn 0 2 (by norm_num) (by norm_num) (by norm_num)
  have u13 : u 1 ≠ u 3 := by exact_mod_cast zn 1 3 (by norm_num) (by norm_num) (by norm_num)
  have u10 : u 1 ≠ u 0 := by exact_mod_cast zn 1 0 (by norm_num) (by norm_num) (by norm_num)
  have u12 : u 1 ≠ u 2 := by exact_mod_cast zn 1 2 (by norm_num) (by norm_num) (by norm_num)
  have u30 : u 3 ≠ u 0 := by exact_mod_cast zn 3 0 (by norm_num) (by norm_num) (by norm_num)
  have u32 : u 3 ≠ u 2 := by exact_mod_cast zn 3 2 (by norm_num) (by norm_num) (by norm_num)
  have n02 : ¬ G.Adj (u 0) (u 2) := fun e => by
    obtain ⟨-, e2⟩ := h.uu _ _ e
    exact zne (n := n) 1 0 (by omega) (by omega) (by norm_num) (by push_cast; linear_combination -e2)
  have n13 : ¬ G.Adj (u 1) (u 3) := fun e => by
    obtain ⟨-, e2⟩ := h.uu _ _ e
    exact zne (n := n) 1 0 (by omega) (by omega) (by norm_num) (by push_cast; linear_combination -e2)
  have hH : ∀ x, (join (cut G S) (u 0) (u 2)).degree x ≤ 3 :=
    join_degree _ (fun x => (cut_degree_le' x).trans (hdeg x))
      ((cut_degree_le _).trans (ho2 0)) ((cut_degree_le _).trans (ho2 2))
  have hb1 : (join (cut G S) (u 0) (u 2)).degree (u 1) ≤ 2 :=
    (join_degree_of_ne _ u10 u12).trans ((cut_degree_le _).trans (ho2 1))
  have hd1 : (join (cut G S) (u 0) (u 2)).degree (u 3) ≤ 2 :=
    (join_degree_of_ne _ u30 u32).trans ((cut_degree_le _).trans (ho2 3))
  have hsub : ∀ x y, (cut G S).Adj x y →
      (join (join (cut G S) (u 0) (u 2)) (u 1) (u 3)).Adj x y :=
    fun _ _ hxy => Or.inl (Or.inl hxy)
  have hX : ∀ x y, (join (join (cut G S) (u 0) (u 2)) (u 1) (u 3)).Adj x y →
      (cut G S).Adj x y ∨ s(x, y) ∈ ({s(u 0, u 2), s(u 1, u 3)} : Finset (Sym2 V)) := by
    intro x y hxy
    rcases join_adj hxy with h1 | e
    · rcases join_adj h1 with h2 | e
      · exact Or.inl h2
      · exact Or.inr (by rw [e]; simp)
    · exact Or.inr (by rw [e]; simp)
  have hR : ∀ e ∈ Finset.univ.image (fun i => s(v i, u i)), e ∈ G.edgeSet ∧ ∃ x ∈ e, x ∈ S := by
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    exact ⟨h.pend i, v i, Sym2.mem_mk_left _ _, hvS i⟩
  have hRc : (Finset.univ.image (fun i : ZMod n => s(v i, u i))).card = n := by
    rw [Finset.card_image_of_injective, Finset.card_univ, ZMod.card]
    intro i j e
    rcases Sym2.eq_iff.1 e with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact h.inj e1
    · exact absurd e1.symm (h.uv j i)
  obtain ⟨col, hcol⟩ := colour_of IH (join (join (cut G S) (u 0) (u 2)) (u 1) (u 3))
    (join_degree _ hH hb1 hd1) _ _ hR hX
    (by rw [hRc]; exact (Finset.card_le_two).trans_lt (by omega))
  have hc : Strong (cut G S) col := hcol.mono hsub
  have hA1 : (join (join (cut G S) (u 0) (u 2)) (u 1) (u 3)).Adj (u 0) (u 2) :=
    Or.inl (Or.inr ⟨u02, Or.inl ⟨rfl, rfl⟩⟩)
  have hA2 : (join (join (cut G S) (u 0) (u 2)) (u 1) (u 3)).Adj (u 1) (u 3) :=
    Or.inr ⟨u13, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨ce, cf, hce, hanti⟩ := hlist (fun i => A G S col (u i)) (fun i => B G S col (u i))
    (col s(u 0, u 2)) (col s(u 1, u 3))
    (fun i => ⟨A_sub_B (huS i), A_card_le.trans (ho2 i),
      (B_card_le hdeg).trans (by have := ho2 i; omega)⟩)
    (aux_disj hsub hcol hA1 n02 (huS 0) (huS 2))
    (by
      rw [Finset.mem_union]
      rintro (hm | hm)
      exacts [aux_notin hsub hcol hA1 n02 (huS 0) hm, aux_notin' hsub hcol hA1 n02 (huS 2) hm])
    (aux_disj hsub hcol hA2 n13 (huS 1) (huS 3))
    (by
      rw [Finset.mem_union]
      rintro (hm | hm)
      exacts [aux_notin hsub hcol hA2 n13 (huS 1) hm, aux_notin' hsub hcol hA2 n13 (huS 3) hm])
  refine bridge col hc
    ((Finset.univ : Finset (ZMod n)).toList.map (fun i => (s(v (i - 1), v i), ce i)) ++
      (Finset.univ : Finset (ZMod n)).toList.map (fun i => (s(v i, u i), cf i))) ?_ ?_ ?_
  · intro a b hab ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    rcases h.nb i b hab with rfl | rfl | rfl
    · refine ⟨_, List.mem_append_left _ (List.mem_map.2
        ⟨i + 1, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩), ?_⟩
      show s(v (i + 1 - 1), v (i + 1)) = s(v i, v (i + 1))
      rw [add_sub_cancel_right]
    · exact ⟨_, List.mem_append_left _ (List.mem_map.2
        ⟨i, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩), Sym2.eq_swap⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_map.2
        ⟨i, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩), rfl⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
    · exact fun hm => (hce i).1 (cyc_sub (hout (i - 1)) (hout i) hm)
    · exact fun hm => (hce i).2.1 (pend_sub (hout i) (huS i) hm)
  · refine List.pairwise_of_forall_mem_list fun p hp q hq heq => ?_
    rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp <;>
      rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨j, -, rfl⟩ := List.mem_map.1 hq <;>
      dsimp only at heq ⊢
    · by_cases hij : i = j
      · subst hij
        exact Or.inl rfl
      refine Or.inr fun hcf => ?_
      rcases h.key_ee hcf with e | e | e | e | e
      · exact hij e.symm
      · subst e
        exact (hce i).2.2.1 heq
      · subst e
        exact (hce i).2.2.2.1 heq
      · subst e
        exact (hce j).2.2.1 heq.symm
      · subst e
        exact (hce j).2.2.2.1 heq.symm
    · refine Or.inr fun hcf => ?_
      obtain ⟨-, -, -, -, -, c4, c5, c6, c7⟩ := hce i
      rcases h.key_ef hcf with e | e | e | e <;> subst e
      exacts [c4 heq, c5 heq, c6 heq, c7 heq]
    · refine Or.inr fun hcf => ?_
      obtain ⟨-, -, -, -, -, c4, c5, c6, c7⟩ := hce j
      rcases h.key_ef hcf.symm with e | e | e | e <;> subst e
      exacts [c4 heq.symm, c5 heq.symm, c6 heq.symm, c7 heq.symm]
    · by_cases hij : i = j
      · subst hij
        exact Or.inl rfl
      refine Or.inr fun hcf => ?_
      rcases h.key_ff hcf with e | e | e | ⟨e6, e⟩
      · exact hij e.symm
      · subst e
        exact (hce i).2.2.2.2.1 heq
      · subst e
        exact (hce j).2.2.2.2.1 heq.symm
      · subst e
        exact hanti e6 i heq

end OMA.SE4

open OMA.SE OMA.SE4 in
theorem OMA.solution : OMA.R_opg_strong_edge_colouring_conjecture_R2_H2_R1_H4_R1.H1 := by
  intro V _ G _ hreg h3c h4c h5c IH hlist
  classical
  have hdeg : ∀ v, G.degree v ≤ 3 := fun v => by rcases hreg v with h | h <;> omega
  by_cases hE : ∃ a b, G.Adj a b
  · obtain ⟨a, b, hab⟩ := hE
    obtain ⟨n, _, v, u, h⟩ := exists_cyc hreg h3c h4c h5c hab
    exact colour hdeg IH h (hlist n h.six)
  · refine ⟨fun _ => 0, fun e f _ _ => ?_⟩
    exfalso
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ x y => exact hE ⟨x, y, he⟩
