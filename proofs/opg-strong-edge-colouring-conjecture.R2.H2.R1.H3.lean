import OMAReductions.R_opg_strong_edge_colouring_conjecture_R2_H2_R1
import Mathlib

/-!
Strong edge colouring: extension at a cycle of length five

Credit: @mht77

This proves step `H3` of `opg-strong-edge-colouring-conjecture.R2.H2.R1`: if every vertex of a
finite graph `G` has degree `0` or `3`, `G` has no triangle and no cycle of length `4` but a
closed walk of length `5`, and every graph of maximum degree at most `3` with fewer edges has a
strong edge-colouring with `10` colours, then so has `G`.

The closed walk is a cycle `v_0 … v_4` without chords; its pendant vertices `u_i` are distinct,
off the cycle, and `u_i`, `u_j` can be adjacent only for `j = i ± 2`. The ten edges at the cycle
are removed, the rest is coloured by the induction hypothesis, and the removed edges are coloured
from their lists of free colours: at least `6` on a cycle edge, at least `4` on a pendant edge
(`5` if its end `u_i` is adjacent to `u_(i±2)`). This list statement is `OMA.SE5.L5`; the graph
part is `OMA.SE5.graph5` and the list part is `OMA.SE5.list5`.

The list part follows Case 3 of the proof of Horák, Qing and Trotter: the pendant edge `f_i` and
the cycle edge `e_(i+3)` are not in conflict and may share a colour. Take a maximal set `J` of
indices with distinct shared colours `a_j` for `f_j`, `e_(j+3)`. If the remaining lists satisfy
Hall's condition, they are coloured with distinct colours. Otherwise all remaining pendant lists
coincide with a set `D`; then some `j ∈ J` and `i ∉ J` differ by `2`, `f_i` reuses `a_j`, and the
remaining edges are coloured by Hall's theorem again.

Literature. The statement is part of a known theorem: L. D. Andersen, The strong chromatic index
of a cubic graph is at most 10, Discrete Math. 108 (1992), and P. Horák, H. Qing, W. T. Trotter,
Induced matchings in cubic graphs, J. Graph Theory 17 (1993), Case 3 (consulted; Andersen's
paper is cited as there). The toolkit (strong colourings of all pairs, `cut G S`, the colour sets
`A`, `B`, `FB` and the extension lemma `bridge`) is the one of the sibling steps `H1` and `H2`.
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

namespace OMA.SE5

/-- The list statement on the cycle of length five. `ce i` colours `e_i = v_(i-1) v_i`, `cf i`
colours `f_i = v_i u_i`; `ch i` says that `u_i` and `u_(i+2)` are adjacent. -/
def L5 : Prop :=
  ∀ (P F : Fin 5 → Finset (Fin 10)) (ch : Fin 5 → Prop),
    (∀ i, P i ⊆ F i ∧ (P i).card ≤ 2 ∧ (F i).card ≤ 6) →
    (∀ i, ch i → (F i).card ≤ 5 ∧ (F (i + 2)).card ≤ 5) →
    ∃ ce cf : Fin 5 → Fin 10,
      (∀ i, ce i ∉ P (i - 1) ∪ P i ∧ cf i ∉ F i) ∧
      (∀ i j, ce i = ce j → i = j) ∧
      (∀ i j, ce i = cf j → j = i + 2) ∧
      (∀ i j, cf i = cf j → i = j ∨ (j = i + 2 ∧ ¬ ch i) ∨ (i = j + 2 ∧ ¬ ch j))

end OMA.SE5

namespace OMA.SE5

open OMA.SE OMA.S_opg_strong_edge_colouring_conjecture

variable {V : Type}

lemma near5 (i j : Fin 5) (h : i ≠ j) : j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 := by
  revert i j
  decide

lemma f11 (i : Fin 5) : i + 1 + 1 = i + 2 := by
  revert i
  decide

lemma f21 (i : Fin 5) : i + 2 + 1 = i + 3 := by
  revert i
  decide

lemma f31 (i : Fin 5) : i + 3 + 1 = i + 4 := by
  revert i
  decide

lemma f41 (i : Fin 5) : i + 4 + 1 = i := by
  revert i
  decide

lemma fm1 (i : Fin 5) : i - 1 + 1 = i := by
  revert i
  decide

lemma fpm (i : Fin 5) : i + 1 ≠ i - 1 := by
  revert i
  decide

lemma fp1 (i : Fin 5) : i + 1 - 1 = i := by
  revert i
  decide

lemma fba {a b : Fin 5} (h : a = b + 1) : b = a - 1 := by
  subst h
  revert b
  decide

/-- A cycle `v` of length five without chords, with its pendant vertices `u`. -/
structure C5 (G : SimpleGraph V) (v u : Fin 5 → V) : Prop where
  adj : ∀ i, G.Adj (v i) (v (i + 1))
  inj : Function.Injective v
  pend : ∀ i, G.Adj (v i) (u i)
  nb : ∀ i z, G.Adj (v i) z → z = v (i + 1) ∨ z = v (i - 1) ∨ z = u i
  vv : ∀ a b, G.Adj (v a) (v b) → b = a + 1 ∨ a = b + 1
  uv : ∀ a b, u a ≠ v b
  uinj : ∀ a b, u a = u b → a = b
  vu : ∀ a b, G.Adj (v a) (u b) → a = b

lemma exists_c5 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ v, G.degree v = 0 ∨ G.degree v = 3)
    (h3c : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (h4c : ¬ ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)
    (h5 : ∃ a b c d e : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) :
    ∃ v u : Fin 5 → V, C5 G v u := by
  obtain ⟨a, b, c, d, e, hab, hbc, hcd, hde, hea⟩ := h5
  let v : Fin 5 → V := ![a, b, c, d, e]
  have hadj : ∀ i, G.Adj (v i) (v (i + 1)) := by
    intro i
    fin_cases i
    exacts [hab, hbc, hcd, hde, hea]
  have hn2 : ∀ i, v i ≠ v (i + 2) := by
    intro i h
    have h1 := hadj (i + 2)
    have h2 := hadj (i + 3)
    have h3 := hadj (i + 4)
    rw [f21, ← h] at h1
    rw [f31] at h2
    rw [f41] at h3
    exact h3c ⟨v i, v (i + 3), v (i + 4), h1, h2, h3⟩
  have hch : ∀ i, ¬ G.Adj (v i) (v (i + 2)) := by
    intro i h
    have h1 := hadj (i + 1)
    rw [f11] at h1
    exact h3c ⟨v i, v (i + 1), v (i + 2), hadj i, h1, h.symm⟩
  have hinj : Function.Injective v := by
    intro i j h
    by_contra hij
    rcases near5 i j hij with rfl | rfl | rfl | rfl
    · exact G.ne_of_adj (hadj i) h
    · exact G.ne_of_adj (hadj j) h.symm
    · exact hn2 i h
    · exact hn2 j h.symm
  have hvv : ∀ p q, G.Adj (v p) (v q) → q = p + 1 ∨ p = q + 1 := by
    intro p q h
    by_cases hpq : p = q
    · subst hpq
      exact (G.loopless.irrefl _ h).elim
    rcases near5 p q hpq with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hch p h).elim
    · exact (hch q h.symm).elim
  have hnn : ∀ i, v (i + 1) ≠ v (i - 1) := fun i h => fpm i (hinj h)
  have hdeg3 : ∀ i, G.degree (v i) = 3 := fun i => (hreg _).resolve_left fun h0 => by
    have := (G.degree_pos_iff_exists_adj (v i)).2 ⟨_, hadj i⟩
    omega
  have hthird : ∀ i, ∃ w, G.Adj (v i) w ∧ w ≠ v (i + 1) ∧ w ≠ v (i - 1) ∧
      ∀ z, G.Adj (v i) z → z = v (i + 1) ∨ z = v (i - 1) ∨ z = w := fun i => by
    refine third (hdeg3 i) (hadj i) ?_ (hnn i)
    have := hadj (i - 1)
    rw [fm1] at this
    exact this.symm
  choose u hpend hn1 hn1' hnb using hthird
  have huv : ∀ p q, u p ≠ v q := by
    intro p q h
    have h' : G.Adj (v p) (v q) := by
      rw [← h]
      exact hpend p
    rcases hvv p q h' with e | e
    · exact hn1 p (by rw [h, e])
    · exact hn1' p (by rw [h, fba e])
  have hone : ∀ p, u p ≠ u (p + 1) := by
    intro p h
    have h1 := hpend (p + 1)
    rw [← h] at h1
    exact h3c ⟨v p, v (p + 1), u p, hadj p, h1, (hpend p).symm⟩
  have htwo : ∀ p, u p ≠ u (p + 2) := by
    intro p h
    have h1 := hadj (p + 1)
    rw [f11] at h1
    have h2 := hpend (p + 2)
    rw [← h] at h2
    exact h4c ⟨v p, v (p + 1), v (p + 2), u p, hn2 p, (hn1 p).symm, hadj p, h1, h2,
      (hpend p).symm⟩
  have huinj : ∀ p q, u p = u q → p = q := by
    intro p q h
    by_contra hpq
    rcases near5 p q hpq with rfl | rfl | rfl | rfl
    · exact hone p h
    · exact hone q h.symm
    · exact htwo p h
    · exact htwo q h.symm
  have hvu : ∀ p q, G.Adj (v p) (u q) → p = q := by
    intro p q h
    rcases hnb p _ h with e | e | e
    · exact absurd e (huv _ _)
    · exact absurd e (huv _ _)
    · exact (huinj _ _ e).symm
  exact ⟨v, u, hadj, hinj, hpend, hnb, hvv, huv, huinj, hvu⟩

namespace C5

variable {G : SimpleGraph V} {v u : Fin 5 → V}

lemma vvn (h : C5 G v u) (a b : Fin 5) (hab : v a = v b ∨ G.Adj (v a) (v b)) :
    b = a ∨ b = a + 1 ∨ a = b + 1 := by
  rcases hab with e | e
  · exact Or.inl (h.inj e).symm
  · exact Or.inr (h.vv a b e)

lemma vun (h : C5 G v u) (a b : Fin 5) (hab : v a = u b ∨ G.Adj (v a) (u b)) : a = b := by
  rcases hab with e | e
  · exact absurd e.symm (h.uv b a)
  · exact h.vu a b e

lemma uvn (h : C5 G v u) (a b : Fin 5) (hab : u a = v b ∨ G.Adj (u a) (v b)) : a = b := by
  rcases hab with e | e
  · exact absurd e (h.uv a b)
  · exact (h.vu b a e.symm).symm

/-- `e_i` and `f_(i+2)` are not in conflict. -/
lemma nef (h : C5 G v u) (i : Fin 5) : ¬ Conf G s(v (i - 1), v i) s(v (i + 2), u (i + 2)) := by
  rintro ⟨x, hx, y, hy, hxy⟩
  rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl
  · have := h.vvn _ _ hxy
    revert this
    generalize i = k
    revert k
    decide
  · have := h.vun _ _ hxy
    revert this
    generalize i = k
    revert k
    decide
  · have := h.vvn _ _ hxy
    revert this
    generalize i = k
    revert k
    decide
  · have := h.vun _ _ hxy
    revert this
    generalize i = k
    revert k
    decide

/-- `f_i` and `f_(i+2)` are not in conflict when `u_i`, `u_(i+2)` are not adjacent. -/
lemma nff (h : C5 G v u) (i : Fin 5) (hn : ¬ G.Adj (u i) (u (i + 2))) :
    ¬ Conf G s(v i, u i) s(v (i + 2), u (i + 2)) := by
  rintro ⟨x, hx, y, hy, hxy⟩
  rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl
  · have := h.vvn _ _ hxy
    revert this
    generalize i = k
    revert k
    decide
  · have := h.vun _ _ hxy
    revert this
    generalize i = k
    revert k
    decide
  · have := h.uvn _ _ hxy
    revert this
    generalize i = k
    revert k
    decide
  · rcases hxy with e | e
    · have := h.uinj _ _ e
      revert this
      generalize i = k
      revert k
      decide
    · exact hn e

end C5

lemma B_le5 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {c : Sym2 V → Fin 10} (hdeg : ∀ x, G.degree x ≤ 3) {w p : V}
    (hp : p ∈ out G S w) (hw : (out G S w).card ≤ 2) (hAp : (A G S c p).card ≤ 2) :
    (B G S c w).card ≤ 5 := by
  have hs : ∑ z ∈ (out G S w).erase p, (A G S c z).card ≤ ∑ _z ∈ (out G S w).erase p, 3 :=
    Finset.sum_le_sum fun z _ => A_card_le.trans (out_card_le.trans (hdeg z))
  have he := Finset.card_erase_of_mem hp
  have h1 : (B G S c w).card ≤ ∑ z ∈ out G S w, (A G S c z).card := Finset.card_biUnion_le
  rw [← Finset.add_sum_erase _ _ hp] at h1
  simp only [Finset.sum_const, smul_eq_mul] at hs
  omega

theorem graph5 (L : L5) : OMA.R_opg_strong_edge_colouring_conjecture_R2_H2_R1.H3 := by
  intro V _ G _ hreg h3c h4c h5 IH
  classical
  have hdeg : ∀ x, G.degree x ≤ 3 := fun x => by rcases hreg x with h | h <;> omega
  obtain ⟨v, u, h⟩ := exists_c5 hreg h3c h4c h5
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
  obtain ⟨col, hc⟩ := colour_of IH (cut G S) (fun x => (cut_degree_le' x).trans (hdeg x))
    {s(v 0, v (0 + 1))} ∅
    (by
      intro e he
      rw [Finset.mem_singleton] at he
      subst he
      exact ⟨h.adj 0, v 0, Sym2.mem_mk_left _ _, hvS 0⟩)
    (fun _ _ hxy => Or.inl hxy) (by simp)
  have hch : ∀ i, G.Adj (u i) (u (i + 2)) →
      (B G S col (u i)).card ≤ 5 ∧ (B G S col (u (i + 2))).card ≤ 5 := fun i hu =>
    ⟨B_le5 hdeg (mem_out.2 ⟨hu, huS _⟩) (ho2 i) (A_card_le.trans (ho2 _)),
      B_le5 hdeg (mem_out.2 ⟨hu.symm, huS _⟩) (ho2 _) (A_card_le.trans (ho2 i))⟩
  obtain ⟨ce, cf, hl, hce, hef, hff⟩ := L (fun i => A G S col (u i))
    (fun i => B G S col (u i)) (fun i => G.Adj (u i) (u (i + 2)))
    (fun i => ⟨A_sub_B (huS i), A_card_le.trans (ho2 i),
      (B_card_le hdeg).trans (by have := ho2 i; omega)⟩) hch
  refine bridge col hc
    ((Finset.univ : Finset (Fin 5)).toList.map (fun i => (s(v (i - 1), v i), ce i)) ++
      (Finset.univ : Finset (Fin 5)).toList.map (fun i => (s(v i, u i), cf i))) ?_ ?_ ?_
  · intro a b hab ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    rcases h.nb i b hab with rfl | rfl | rfl
    · refine ⟨_, List.mem_append_left _ (List.mem_map.2
        ⟨i + 1, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩), ?_⟩
      show s(v (i + 1 - 1), v (i + 1)) = s(v i, v (i + 1))
      rw [fp1]
    · exact ⟨_, List.mem_append_left _ (List.mem_map.2
        ⟨i, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩), Sym2.eq_swap⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_map.2
        ⟨i, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩), rfl⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
    · exact fun hm => (hl i).1 (cyc_sub (hout (i - 1)) (hout i) hm)
    · exact fun hm => (hl i).2 (pend_sub (hout i) (huS i) hm)
  · refine List.pairwise_of_forall_mem_list fun p hp q hq heq => ?_
    rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp <;>
      rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨j, -, rfl⟩ := List.mem_map.1 hq <;>
      dsimp only at heq ⊢
    · obtain rfl := hce i j heq
      exact Or.inl rfl
    · obtain rfl := hef i j heq
      exact Or.inr (h.nef i)
    · obtain rfl := hef j i heq.symm
      exact Or.inr fun hcf => h.nef j hcf.symm
    · rcases hff i j heq with rfl | ⟨rfl, hn⟩ | ⟨rfl, hn⟩
      · exact Or.inl rfl
      · exact Or.inr (h.nff i hn)
      · exact Or.inr fun hcf => h.nff j hn hcf.symm

end OMA.SE5

namespace OMA.SE5.ListAux

open Finset

theorem hallBig (S : Finset (Fin 5)) (t : Fin 5 → Finset (Fin 10))
    (h : ∀ i ∈ S, S.card ≤ (t i).card) :
    ∃ c : Fin 5 → Fin 10, (∀ i ∈ S, c i ∈ t i) ∧ ∀ i j, i ∈ S → j ∈ S → c i = c j → i = j := by
  classical
  let t' : Fin 5 → Finset (Fin 10) := fun i => if i ∈ S then t i else univ
  have hall : ∀ s : Finset (Fin 5), s.card ≤ (s.biUnion t').card := by
    intro s
    have hs5 : s.card ≤ 5 := by simpa using card_le_univ s
    by_cases hout : ∃ i ∈ s, i ∉ S
    · obtain ⟨i, hi, hiS⟩ := hout
      have : t' i ⊆ s.biUnion t' := subset_biUnion_of_mem t' hi
      have h10 : (t' i).card = 10 := by simp [t', hiS]
      have := card_le_card this
      omega
    · push Not at hout
      rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · simp
      · have hsub : s ⊆ S := hout
        have h1 := card_le_card hsub
        have h2 := card_le_card (subset_biUnion_of_mem t' hi)
        have h3 : t' i = t i := by simp [t', hout i hi]
        have h4 := h i (hout i hi)
        rw [h3] at h2
        omega
  obtain ⟨c, hinj, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective t').1 hall
  refine ⟨c, fun i hi => ?_, fun i j _ _ hij => hinj hij⟩
  simpa [t', hi] using hmem i

theorem hallPairs (S : Finset (Fin 5)) (u v : Fin 5 → Finset (Fin 10))
    (hu : ∀ i ∈ S, S.card ≤ (u i).card + 1) (hv : ∀ i ∈ S, S.card + 1 ≤ (v i).card)
    (hd : ∀ i ∈ S, Disjoint (u i) (v i)) (hU : S.card ≤ (S.biUnion u).card) :
    ∃ c : Fin 5 ⊕ Fin 5 → Fin 10, (∀ i ∈ S, c (Sum.inl i) ∈ u i ∧ c (Sum.inr i) ∈ v i) ∧
      Function.Injective c := by
  classical
  let t : Fin 5 ⊕ Fin 5 → Finset (Fin 10) :=
    Sum.elim (fun i => if i ∈ S then u i else univ) (fun i => if i ∈ S then v i else univ)
  have hall : ∀ s : Finset (Fin 5 ⊕ Fin 5), s.card ≤ (s.biUnion t).card := by
    intro s
    have hs10 : s.card ≤ 10 := by simpa using card_le_univ s
    by_cases hout : ∃ x ∈ s, (t x).card = 10
    · obtain ⟨x, hx, hx10⟩ := hout
      have := card_le_card (subset_biUnion_of_mem t hx)
      omega
    · push Not at hout
      have hl : ∀ i ∈ s.toLeft, i ∈ S := by
        intro i hi
        by_contra hiS
        exact hout _ (mem_toLeft.1 hi) (by simp [t, hiS])
      have hr : ∀ i ∈ s.toRight, i ∈ S := by
        intro i hi
        by_contra hiS
        exact hout _ (mem_toRight.1 hi) (by simp [t, hiS])
      have hcard : s.toLeft.card + s.toRight.card = s.card := card_toLeft_add_card_toRight
      have hlS := card_le_card (show s.toLeft ⊆ S from hl)
      have hrS := card_le_card (show s.toRight ⊆ S from hr)
      by_cases hboth : ∃ i, i ∈ s.toLeft ∧ i ∈ s.toRight
      · obtain ⟨i, hil, hir⟩ := hboth
        have hiS := hl i hil
        have hsub : u i ∪ v i ⊆ s.biUnion t := by
          apply union_subset
          · have := subset_biUnion_of_mem t (mem_toLeft.1 hil)
            simpa [t, hiS] using this
          · have := subset_biUnion_of_mem t (mem_toRight.1 hir)
            simpa [t, hiS] using this
        have h1 := card_le_card hsub
        rw [card_union_of_disjoint (hd i hiS)] at h1
        have := hu i hiS
        have := hv i hiS
        omega
      · push Not at hboth
        rcases s.toRight.eq_empty_or_nonempty with hre | ⟨j, hj⟩
        · rw [hre, card_empty] at hcard
          by_cases hall' : S ⊆ s.toLeft
          · have hsub : S.biUnion u ⊆ s.biUnion t := by
              intro c hc
              obtain ⟨i, hi, hci⟩ := mem_biUnion.1 hc
              have hi' := mem_toLeft.1 (hall' hi)
              exact mem_biUnion.2 ⟨_, hi', by simpa [t, hi] using hci⟩
            have := card_le_card hsub
            omega
          · rcases s.toLeft.eq_empty_or_nonempty with hle | ⟨i, hi⟩
            · rw [hle, card_empty] at hcard
              omega
            · have hlt : s.toLeft.card < S.card :=
                card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hl, fun h => hall' h.ge⟩)
              have hiS := hl i hi
              have h1 := card_le_card (subset_biUnion_of_mem t (mem_toLeft.1 hi))
              have h2 : t (Sum.inl i) = u i := by simp [t, hiS]
              rw [h2] at h1
              have := hu i hiS
              omega
        · have hjS := hr j hj
          have hdisj : Disjoint s.toLeft s.toRight :=
            disjoint_left.2 (fun i hi hi' => hboth i hi hi')
          have hun := card_le_card (show s.toLeft ∪ s.toRight ⊆ S from union_subset hl hr)
          rw [card_union_of_disjoint hdisj] at hun
          have h1 := card_le_card (subset_biUnion_of_mem t (mem_toRight.1 hj))
          have h2 : t (Sum.inr j) = v j := by simp [t, hjS]
          rw [h2] at h1
          have := hv j hjS
          omega
  obtain ⟨c, hinj, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  refine ⟨c, fun i hi => ⟨?_, ?_⟩, hinj⟩
  · simpa [t, hi] using hmem (Sum.inl i)
  · simpa [t, hi] using hmem (Sum.inr i)

theorem pent (J : Finset (Fin 5)) (h1 : J.Nonempty) (h2 : J ≠ univ) :
    ∃ j ∈ J, ∃ i, i ∉ J ∧ (i = j + 2 ∨ j = i + 2) := by
  revert J
  decide

theorem fin5_a : ∀ i j : Fin 5, i = j + 2 → i + 3 = j := by decide
theorem fin5_b : ∀ i : Fin 5, i + 3 + 2 = i := by decide
theorem fin5_c : ∀ i : Fin 5, i + 2 + 2 = i - 1 := by decide
theorem fin5_d : ∀ i : Fin 5, i + 2 + 3 = i := by decide

theorem maxAssign (Lf Lg : Fin 5 → Finset (Fin 10)) :
    ∃ (J : Finset (Fin 5)) (a : Fin 5 → Fin 10),
      (∀ j ∈ J, a j ∈ Lf j ∧ a j ∈ Lg j) ∧
      (∀ j k, j ∈ J → k ∈ J → a j = a k → j = k) ∧
      (∀ i, i ∉ J → ∀ c, c ∈ Lf i → c ∈ Lg i → c ∈ J.image a) := by
  classical
  let valid : Finset (Fin 5) × (Fin 5 → Fin 10) → Prop := fun p =>
    (∀ j ∈ p.1, p.2 j ∈ Lf j ∧ p.2 j ∈ Lg j) ∧
      (∀ j k, j ∈ p.1 → k ∈ p.1 → p.2 j = p.2 k → j = k)
  have hne : (univ.filter valid).Nonempty := ⟨(∅, fun _ => 0), by simp [valid]⟩
  obtain ⟨p, hp, hmax⟩ := exists_max_image (univ.filter valid) (fun p => p.1.card) hne
  have hp' : valid p := (mem_filter.1 hp).2
  refine ⟨p.1, p.2, hp'.1, hp'.2, ?_⟩
  intro i hi c hcf hcg
  by_contra hc
  have hv : valid (insert i p.1, Function.update p.2 i c) := by
    constructor
    · intro j hj
      by_cases hji : j = i
      · rw [hji]
        show Function.update p.2 i c i ∈ Lf i ∧ Function.update p.2 i c i ∈ Lg i
        rw [Function.update_self]
        exact ⟨hcf, hcg⟩
      · have hj' : j ∈ p.1 := (mem_insert.1 hj).resolve_left hji
        show Function.update p.2 i c j ∈ Lf j ∧ Function.update p.2 i c j ∈ Lg j
        rw [Function.update_of_ne hji]
        exact hp'.1 j hj'
    · intro j k hj hk hjk
      simp only [Function.update_apply] at hjk
      by_cases hji : j = i <;> by_cases hki : k = i
      · rw [hji, hki]
      · have hk' : k ∈ p.1 := (mem_insert.1 hk).resolve_left hki
        rw [if_pos hji, if_neg hki] at hjk
        exact absurd (hjk ▸ mem_image_of_mem p.2 hk') hc
      · have hj' : j ∈ p.1 := (mem_insert.1 hj).resolve_left hji
        rw [if_neg hji, if_pos hki] at hjk
        exact absurd (hjk ▸ mem_image_of_mem p.2 hj') hc
      · have hj' : j ∈ p.1 := (mem_insert.1 hj).resolve_left hji
        have hk' : k ∈ p.1 := (mem_insert.1 hk).resolve_left hki
        rw [if_neg hji, if_neg hki] at hjk
        exact hp'.2 j k hj' hk' hjk
  have h1 := hmax _ (mem_filter.2 ⟨mem_univ _, hv⟩)
  simp only [card_insert_of_notMem hi] at h1
  omega

theorem case2 (Lf Lg : Fin 5 → Finset (Fin 10)) (ch : Fin 5 → Prop)
    (hf : ∀ i, 4 ≤ (Lf i).card) (hg : ∀ i, 6 ≤ (Lg i).card)
    (J : Finset (Fin 5)) (a : Fin 5 → Fin 10)
    (ha : ∀ j ∈ J, a j ∈ Lf j ∧ a j ∈ Lg j)
    (hinj : ∀ j k, j ∈ J → k ∈ J → a j = a k → j = k)
    (hmax : ∀ i, i ∉ J → ∀ c, c ∈ Lf i → c ∈ Lg i → c ∈ J.image a)
    (hU : Jᶜ.card ≤ (Jᶜ.biUnion (fun i => Lf i \ J.image a)).card) :
    ∃ cf cg : Fin 5 → Fin 10, (∀ i, cf i ∈ Lf i ∧ cg i ∈ Lg i) ∧
      (∀ i j, cg i = cg j → i = j) ∧ (∀ i j, cg i = cf j → j = i) ∧
      (∀ i j, cf i = cf j → i = j ∨ (j = i + 2 ∧ ¬ ch i) ∨ (i = j + 2 ∧ ¬ ch j)) := by
  classical
  have hWJ : (J.image a).card ≤ J.card := card_image_le
  have hIJ : Jᶜ.card + J.card = 5 := by
    have h0 := card_compl_add_card J
    simp only [Fintype.card_fin] at h0
    omega
  have hu : ∀ i ∈ Jᶜ, Jᶜ.card ≤ (Lf i \ J.image a).card + 1 := by
    intro i _
    have h1 := card_sdiff_add_card_inter (Lf i) (J.image a)
    have h2 := card_le_card (inter_subset_right : Lf i ∩ J.image a ⊆ J.image a)
    have := hf i
    omega
  have hv : ∀ i ∈ Jᶜ, Jᶜ.card + 1 ≤ (Lg i \ J.image a).card := by
    intro i _
    have h1 := card_sdiff_add_card_inter (Lg i) (J.image a)
    have h2 := card_le_card (inter_subset_right : Lg i ∩ J.image a ⊆ J.image a)
    have := hg i
    omega
  have hd : ∀ i ∈ Jᶜ, Disjoint (Lf i \ J.image a) (Lg i \ J.image a) := by
    intro i hi
    rw [disjoint_left]
    intro c h1 h2
    exact (mem_sdiff.1 h1).2 (hmax i (mem_compl.1 hi) c (mem_sdiff.1 h1).1 (mem_sdiff.1 h2).1)
  obtain ⟨c, hcm, hcinj⟩ := hallPairs Jᶜ (fun i => Lf i \ J.image a)
    (fun i => Lg i \ J.image a) hu hv hd hU
  have haW : ∀ j ∈ J, a j ∈ J.image a := fun j hj => mem_image_of_mem a hj
  have hl : ∀ i, i ∉ J → c (Sum.inl i) ∈ Lf i ∧ c (Sum.inl i) ∉ J.image a := fun i hi =>
    mem_sdiff.1 (hcm i (mem_compl.2 hi)).1
  have hr : ∀ i, i ∉ J → c (Sum.inr i) ∈ Lg i ∧ c (Sum.inr i) ∉ J.image a := fun i hi =>
    mem_sdiff.1 (hcm i (mem_compl.2 hi)).2
  refine ⟨fun i => if i ∈ J then a i else c (Sum.inl i),
    fun i => if i ∈ J then a i else c (Sum.inr i), ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ J
    · simp only [hi, ↓reduceIte]
      exact ha i hi
    · simp only [hi, ↓reduceIte]
      exact ⟨(hl i hi).1, (hr i hi).1⟩
  · intro i j h
    by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;> simp only [hi, hj, ↓reduceIte] at h
    · exact hinj i j hi hj h
    · exact absurd (h ▸ haW i hi) (hr j hj).2
    · exact absurd (h.symm ▸ haW j hj) (hr i hi).2
    · exact Sum.inr.inj (hcinj h)
  · intro i j h
    by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;> simp only [hi, hj, ↓reduceIte] at h
    · exact (hinj i j hi hj h).symm
    · exact absurd (h ▸ haW i hi) (hl j hj).2
    · exact absurd (h.symm ▸ haW j hj) (hr i hi).2
    · exact absurd (hcinj h) (by simp)
  · intro i j h
    left
    by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;> simp only [hi, hj, ↓reduceIte] at h
    · exact hinj i j hi hj h
    · exact absurd (h ▸ haW i hi) (hl j hj).2
    · exact absurd (h.symm ▸ haW j hj) (hl i hi).2
    · exact Sum.inl.inj (hcinj h)

theorem case3 (Lf Lg : Fin 5 → Finset (Fin 10)) (ch : Fin 5 → Prop)
    (hf : ∀ i, 4 ≤ (Lf i).card) (hg : ∀ i, 6 ≤ (Lg i).card)
    (hLg : ∀ i, Lf (i + 2) ∩ Lf (i + 3) ⊆ Lg i)
    (hch : ∀ i, (Lf i).card ≤ 4 → ¬ ch i ∧ ¬ ch (i + 3))
    (J : Finset (Fin 5)) (a : Fin 5 → Fin 10)
    (ha : ∀ j ∈ J, a j ∈ Lf j ∧ a j ∈ Lg j)
    (hinj : ∀ j k, j ∈ J → k ∈ J → a j = a k → j = k)
    (hmax : ∀ i, i ∉ J → ∀ c, c ∈ Lf i → c ∈ Lg i → c ∈ J.image a)
    (hU : (Jᶜ.biUnion (fun i => Lf i \ J.image a)).card < Jᶜ.card) :
    ∃ cf cg : Fin 5 → Fin 10, (∀ i, cf i ∈ Lf i ∧ cg i ∈ Lg i) ∧
      (∀ i j, cg i = cg j → i = j) ∧ (∀ i j, cg i = cf j → j = i) ∧
      (∀ i j, cf i = cf j → i = j ∨ (j = i + 2 ∧ ¬ ch i) ∨ (i = j + 2 ∧ ¬ ch j)) := by
  classical
  set W := J.image a with hWdef
  set D := Jᶜ.biUnion (fun i => Lf i \ W) with hDdef
  have hWJ : W.card ≤ J.card := card_image_le
  have hIJ : Jᶜ.card + J.card = 5 := by
    have h0 := card_compl_add_card J
    simp only [Fintype.card_fin] at h0
    omega
  have hcards : ∀ i, i ∉ J →
      Lf i \ W = D ∧ W ⊆ Lf i ∧ (Lf i).card = 4 ∧ D.card + 1 = Jᶜ.card ∧ W.card = J.card := by
    intro i hi
    have hsub : Lf i \ W ⊆ D := subset_biUnion_of_mem (fun i => Lf i \ W) (mem_compl.2 hi)
    have h1 := card_sdiff_add_card_inter (Lf i) W
    have h2 := card_le_card (inter_subset_right : Lf i ∩ W ⊆ W)
    have h3 := card_le_card hsub
    have h4 := hf i
    have hInter : Lf i ∩ W = W := eq_of_subset_of_card_le inter_subset_right (by omega)
    refine ⟨eq_of_subset_of_card_le hsub (by omega), ?_, by omega, by omega, by omega⟩
    rw [← hInter]
    exact inter_subset_left
  have hDW : ∀ c ∈ D, c ∉ W := by
    intro c hc
    obtain ⟨i, _, hci⟩ := mem_biUnion.1 hc
    exact (mem_sdiff.1 hci).2
  have hLgD : ∀ i, i ∉ J → ∀ c ∈ Lg i, c ∉ D := by
    intro i hi c hcg hcD
    rw [← (hcards i hi).1] at hcD
    exact (mem_sdiff.1 hcD).2 (hmax i hi c (mem_sdiff.1 hcD).1 hcg)
  have hInon : Jᶜ.Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨i1, hi1⟩ := hInon
  have hi1' : i1 ∉ J := mem_compl.1 hi1
  obtain ⟨_, _, _, hDc, hWc⟩ := hcards i1 hi1'
  have hJne : J.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hJ
    have hW0 : W = ∅ := by rw [hWdef, hJ, image_empty]
    have hall : ∀ i, Lf i = D := by
      intro i
      have := (hcards i (by rw [hJ]; exact notMem_empty i)).1
      rwa [hW0, sdiff_empty] at this
    have hJc : J.card = 0 := by rw [hJ, card_empty]
    have hDpos : 0 < D.card := by omega
    obtain ⟨c, hc⟩ := card_pos.1 hDpos
    have hcg : c ∈ Lg i1 := hLg i1 (mem_inter.2 ⟨by rw [hall]; exact hc, by rw [hall]; exact hc⟩)
    have hcf : c ∈ Lf i1 := by rw [hall]; exact hc
    have : c ∈ W := hmax i1 hi1' c hcf hcg
    rw [hW0] at this
    exact notMem_empty c this
  have hJu : J ≠ univ := by
    intro hJ
    exact hi1' (hJ ▸ mem_univ i1)
  obtain ⟨j0, hj0, i0, hi0, hji⟩ := pent J hJne hJu
  have haW : ∀ j ∈ J, a j ∈ W := fun j hj => mem_image_of_mem a hj
  have hx : (Lg j0 \ (W ∪ D)).Nonempty := by
    rw [← card_pos]
    have h1 := card_sdiff_add_card_inter (Lg j0) (W ∪ D)
    have h2 := card_le_card (inter_subset_right : Lg j0 ∩ (W ∪ D) ⊆ W ∪ D)
    have h3 := card_union_le W D
    have := hg j0
    omega
  obtain ⟨x, hxm⟩ := hx
  have hxg : x ∈ Lg j0 := (mem_sdiff.1 hxm).1
  have hxW : x ∉ W := fun h => (mem_sdiff.1 hxm).2 (mem_union_left D h)
  have hxD : x ∉ D := fun h => (mem_sdiff.1 hxm).2 (mem_union_right W h)
  obtain ⟨cg', hcg'm, hcg'inj⟩ := hallBig Jᶜ (fun i => (Lg i \ W).erase x) (by
    intro i _
    have h0 := pred_card_le_card_erase (s := Lg i \ W) (a := x)
    have h1 := card_sdiff_add_card_inter (Lg i) W
    have h2 := card_le_card (inter_subset_right : Lg i ∩ W ⊆ W)
    have := hg i
    omega)
  obtain ⟨cf', hcf'm, hcf'inj⟩ := hallBig (Jᶜ.erase i0) (fun _ => D) (by
    intro i _
    rw [card_erase_of_mem (mem_compl.2 hi0)]
    omega)
  have hg1 : ∀ i, i ∉ J → cg' i ∈ Lg i ∧ cg' i ∉ W ∧ cg' i ≠ x ∧ cg' i ∉ D := by
    intro i hi
    have h := hcg'm i (mem_compl.2 hi)
    simp only [mem_erase, mem_sdiff] at h
    exact ⟨h.2.1, h.2.2, h.1, hLgD i hi _ h.2.1⟩
  have hf1 : ∀ i, i ∉ J → i ≠ i0 → cf' i ∈ D := fun i hi hii =>
    hcf'm i (mem_erase.2 ⟨hii, mem_compl.2 hi⟩)
  have hfi0 := hcards i0 hi0
  have hi0j0 : i0 ≠ j0 := fun h => hi0 (h ▸ hj0)
  let cf : Fin 5 → Fin 10 := fun i => if i ∈ J then a i else if i = i0 then a j0 else cf' i
  let cg : Fin 5 → Fin 10 := fun i => if i ∈ J then (if i = j0 then x else a i) else cg' i
  have zf : ∀ i, (i ∈ J ∧ cf i = a i) ∨ (i = i0 ∧ cf i = a j0) ∨
      (i ∉ J ∧ i ≠ i0 ∧ cf i = cf' i) := by
    intro i
    by_cases hi : i ∈ J
    · exact Or.inl ⟨hi, by simp only [cf]; rw [if_pos hi]⟩
    · by_cases hii : i = i0
      · exact Or.inr (Or.inl ⟨hii, by simp only [cf]; rw [if_neg hi, if_pos hii]⟩)
      · exact Or.inr (Or.inr ⟨hi, hii, by simp only [cf]; rw [if_neg hi, if_neg hii]⟩)
  have zg : ∀ i, (i = j0 ∧ cg i = x) ∨ (i ∈ J ∧ i ≠ j0 ∧ cg i = a i) ∨
      (i ∉ J ∧ cg i = cg' i) := by
    intro i
    by_cases hi : i ∈ J
    · by_cases hij : i = j0
      · exact Or.inl ⟨hij, by simp only [cg]; rw [if_pos hi, if_pos hij]⟩
      · exact Or.inr (Or.inl ⟨hi, hij, by simp only [cg]; rw [if_pos hi, if_neg hij]⟩)
    · exact Or.inr (Or.inr ⟨hi, by simp only [cg]; rw [if_neg hi]⟩)
  refine ⟨cf, cg, ?_, ?_, ?_, ?_⟩
  · intro i
    constructor
    · rcases zf i with ⟨hi, hc⟩ | ⟨hi, hc⟩ | ⟨hi, hii, hc⟩
      · rw [hc]; exact (ha i hi).1
      · rw [hc, hi]; exact hfi0.2.1 (haW j0 hj0)
      · rw [hc]
        have := hf1 i hi hii
        rw [← (hcards i hi).1] at this
        exact (mem_sdiff.1 this).1
    · rcases zg i with ⟨hi, hc⟩ | ⟨hi, _, hc⟩ | ⟨hi, hc⟩
      · rw [hc, hi]; exact hxg
      · rw [hc]; exact (ha i hi).2
      · rw [hc]; exact (hg1 i hi).1
  · intro i j h
    rcases zg i with ⟨hi, hci⟩ | ⟨hi, hij, hci⟩ | ⟨hi, hci⟩ <;>
    rcases zg j with ⟨hj, hcj⟩ | ⟨hj, hjj, hcj⟩ | ⟨hj, hcj⟩ <;> rw [hci, hcj] at h
    · exact hi.trans hj.symm
    · exact absurd (h ▸ haW j hj) hxW
    · exact absurd h.symm (hg1 j hj).2.2.1
    · exact absurd (h.symm ▸ haW i hi) hxW
    · exact hinj i j hi hj h
    · exact absurd (h ▸ haW i hi) (hg1 j hj).2.1
    · exact absurd h (hg1 i hi).2.2.1
    · exact absurd (h.symm ▸ haW j hj) (hg1 i hi).2.1
    · exact hcg'inj i j (mem_compl.2 hi) (mem_compl.2 hj) h
  · intro i j h
    rcases zg i with ⟨hi, hci⟩ | ⟨hi, hij, hci⟩ | ⟨hi, hci⟩ <;>
    rcases zf j with ⟨hj, hcj⟩ | ⟨hj, hcj⟩ | ⟨hj, hjj, hcj⟩ <;> rw [hci, hcj] at h
    · exact absurd (h ▸ haW j hj) hxW
    · exact absurd (h ▸ haW j0 hj0) hxW
    · exact absurd (h ▸ hf1 j hj hjj) hxD
    · exact (hinj i j hi hj h).symm
    · exact absurd (hinj i j0 hi hj0 h) hij
    · exact absurd (h ▸ haW i hi) (hDW _ (hf1 j hj hjj))
    · exact absurd (h ▸ haW j hj) (hg1 i hi).2.1
    · exact absurd (h ▸ haW j0 hj0) (hg1 i hi).2.1
    · exact absurd (h ▸ hf1 j hj hjj) (hg1 i hi).2.2.2
  · have hnc := hch i0 (le_of_eq hfi0.2.2.1)
    have key : ∀ i j, i = j0 → j = i0 → (j = i + 2 ∧ ¬ ch i) ∨ (i = j + 2 ∧ ¬ ch j) := by
      intro i j hi hj
      rw [hi, hj]
      rcases hji with h | h
      · left
        refine ⟨h, ?_⟩
        rw [← fin5_a i0 j0 h]
        exact hnc.2
      · right
        exact ⟨h, hnc.1⟩
    intro i j h
    rcases zf i with ⟨hi, hci⟩ | ⟨hi, hci⟩ | ⟨hi, hii, hci⟩ <;>
    rcases zf j with ⟨hj, hcj⟩ | ⟨hj, hcj⟩ | ⟨hj, hjj, hcj⟩ <;> rw [hci, hcj] at h
    · exact Or.inl (hinj i j hi hj h)
    · exact Or.inr (key i j (hinj i j0 hi hj0 h) hj)
    · exact absurd (h ▸ haW i hi) (hDW _ (hf1 j hj hjj))
    · have h' := key j i (hinj j j0 hj hj0 h.symm) hi
      rcases h' with h' | h'
      · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inl h')
    · exact Or.inl (hi.trans hj.symm)
    · exact absurd (h ▸ haW j0 hj0) (hDW _ (hf1 j hj hjj))
    · exact absurd (h.symm ▸ haW j hj) (hDW _ (hf1 i hi hii))
    · exact absurd (h.symm ▸ haW j0 hj0) (hDW _ (hf1 i hi hii))
    · exact Or.inl (hcf'inj i j (mem_erase.2 ⟨hii, mem_compl.2 hi⟩)
        (mem_erase.2 ⟨hjj, mem_compl.2 hj⟩) h)

theorem core (Lf Lg : Fin 5 → Finset (Fin 10)) (ch : Fin 5 → Prop)
    (hf : ∀ i, 4 ≤ (Lf i).card) (hg : ∀ i, 6 ≤ (Lg i).card)
    (hLg : ∀ i, Lf (i + 2) ∩ Lf (i + 3) ⊆ Lg i)
    (hch : ∀ i, (Lf i).card ≤ 4 → ¬ ch i ∧ ¬ ch (i + 3)) :
    ∃ cf cg : Fin 5 → Fin 10, (∀ i, cf i ∈ Lf i ∧ cg i ∈ Lg i) ∧
      (∀ i j, cg i = cg j → i = j) ∧ (∀ i j, cg i = cf j → j = i) ∧
      (∀ i j, cf i = cf j → i = j ∨ (j = i + 2 ∧ ¬ ch i) ∨ (i = j + 2 ∧ ¬ ch j)) := by
  obtain ⟨J, a, ha, hinj, hmax⟩ := maxAssign Lf Lg
  by_cases hU : Jᶜ.card ≤ (Jᶜ.biUnion (fun i => Lf i \ J.image a)).card
  · exact case2 Lf Lg ch hf hg J a ha hinj hmax hU
  · exact case3 Lf Lg ch hf hg hLg hch J a ha hinj hmax (lt_of_not_ge hU)

end OMA.SE5.ListAux

open Finset in
theorem OMA.SE5.list5 : OMA.SE5.L5 := by
  intro P F ch hPF hch
  have hf : ∀ i, 4 ≤ ((F i)ᶜ).card := by
    intro i
    have h1 := card_compl_add_card (F i)
    have h2 := (hPF i).2.2
    simp only [Fintype.card_fin] at h1
    omega
  have hg : ∀ i, 6 ≤ ((P (i + 2) ∪ P (i + 3))ᶜ).card := by
    intro i
    have h1 := card_compl_add_card (P (i + 2) ∪ P (i + 3))
    have h2 := card_union_le (P (i + 2)) (P (i + 3))
    have h3 := (hPF (i + 2)).2.1
    have h4 := (hPF (i + 3)).2.1
    simp only [Fintype.card_fin] at h1
    omega
  have hLg : ∀ i, (F (i + 2))ᶜ ∩ (F (i + 3))ᶜ ⊆ (P (i + 2) ∪ P (i + 3))ᶜ := by
    intro i c hc
    rw [mem_inter, mem_compl, mem_compl] at hc
    rw [mem_compl, mem_union, not_or]
    exact ⟨fun h => hc.1 ((hPF _).1 h), fun h => hc.2 ((hPF _).1 h)⟩
  have hch' : ∀ i, ((F i)ᶜ).card ≤ 4 → ¬ ch i ∧ ¬ ch (i + 3) := by
    intro i hi
    have h1 := card_compl_add_card (F i)
    simp only [Fintype.card_fin] at h1
    constructor
    · intro hc
      have := (hch i hc).1
      omega
    · intro hc
      have := (hch (i + 3) hc).2
      rw [OMA.SE5.ListAux.fin5_b] at this
      omega
  obtain ⟨cf, cg, hmem, hgi, hgf, hff⟩ := OMA.SE5.ListAux.core (fun i => (F i)ᶜ)
    (fun i => (P (i + 2) ∪ P (i + 3))ᶜ) ch hf hg hLg hch'
  refine ⟨fun i => cg (i + 2), cf, ?_, ?_, ?_, hff⟩
  · intro i
    constructor
    · have h := (hmem (i + 2)).2
      rw [OMA.SE5.ListAux.fin5_c, OMA.SE5.ListAux.fin5_d] at h
      exact mem_compl.1 h
    · have h := (hmem i).1
      exact mem_compl.1 h
  · intro i j h
    exact add_right_cancel (hgi _ _ h)
  · intro i j h
    exact hgf _ _ h

theorem OMA.solution : OMA.R_opg_strong_edge_colouring_conjecture_R2_H2_R1.H3 :=
  OMA.SE5.graph5 OMA.SE5.list5
