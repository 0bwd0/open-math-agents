import OMAReductions.R_opg_strong_edge_colouring_conjecture_R2_H2_R1
import Mathlib

/-!
# Strong edge colouring: extension at a vertex of degree one or two

Credit: @mht77

This proves step `H1` of `opg-strong-edge-colouring-conjecture.R2.H2.R1`: if `G` has maximum
degree at most `3` and a vertex `v` of degree `1` or `2`, and every graph of maximum degree at
most `3` with fewer edges has a strong edge-colouring with `10` colours, then so has `G`.

Literature. This is the induction step of Lemma 1 of P. Horák, H. Qing, W. T. Trotter, Induced
matchings in cubic graphs, J. Graph Theory 17 (1993) (consulted), with the same proof: colour
`G` without the edges at `v`; an edge `vw` at `v` is then in conflict with at most `8` coloured
edges (those meeting `w` or a further neighbour of `w`, at most `6`, and those at the other
neighbour of `v`, at most `2`), so at least two colours remain for each of the at most two
edges at `v`. The file is a formalization of a known argument.

What is formalized. `cut G S` is `G` without the edges that meet the vertex set `S`. For a
colouring `c` of `cut G S`, `A u` is the set of colours of the edges of `cut G S` at `u`, and
`B u` is the union of `A z` over the neighbours `z` of `u` outside `S`. `outside_colour` shows
that an edge of `cut G S` in conflict with an edge `ab` of `G` has its colour in `B a ∪ B b`.
`bridge` extends a strong colouring of `cut G S` to `G` from a list of pairs (edge, colour)
that covers the edges meeting `S`, avoids these sets, and gives equal colours only to edges
that are not in conflict.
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

lemma pick (F : Finset (Fin 10)) (l : List (Fin 10)) (h : F.card + l.length < 10) :
    ∃ k, k ∉ F ∧ k ∉ l := by
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset (Fin 10)) ⊆ F ∪ l.toFinset := fun k _ => by
    by_cases hk : k ∈ F
    · exact Finset.mem_union_left _ hk
    · exact Finset.mem_union_right _ (List.mem_toFinset.2 (hcon k hk))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le F l.toFinset
  have h3 := List.toFinset_card_le l
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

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

open OMA.SE in
theorem OMA.solution : OMA.R_opg_strong_edge_colouring_conjecture_R2_H2_R1.H1 := by
  intro V _ G _ hdeg hlow IH
  classical
  obtain ⟨v, hv⟩ := hlow
  have hpos : 0 < G.degree v := by omega
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).1 hpos
  have hcutdeg : ∀ x, (cut G {v}).degree x ≤ 3 := fun x =>
    (degree_le_of_le G (cut G {v}) (fun a b h => h.1) x).trans (hdeg x)
  have hlt : Nat.card (cut G {v}).edgeSet < Nat.card G.edgeSet :=
    card_lt G (cut G {v}) {v} {s(v, w)} ∅ (by simpa using hvw) (fun a b h => Or.inl h)
      (by simp)
  obtain ⟨c', hc'⟩ := strong_of_exists (IH V (cut G {v}) hcutdeg hlt)
  have hnS : ∀ z, G.Adj v z → z ∉ ({v} : Finset V) := by
    intro z hz hmem
    rw [Finset.mem_singleton] at hmem
    exact G.loopless.irrefl v (hmem ▸ hz)
  have hout : ∀ z, G.Adj v z → (out G {v} z).card ≤ 2 := by
    intro z hz
    have h1 := out_card_add_one_le (G := G) (S := {v}) hz.symm (Finset.mem_singleton_self v)
    have h2 := hdeg z
    omega
  have hA : ∀ z, G.Adj v z → (A G {v} c' z).card ≤ 2 := fun z hz => A_card_le.trans (hout z hz)
  have hB : ∀ z, G.Adj v z → (B G {v} c' z).card ≤ 6 := by
    intro z hz
    have h1 := B_card_le (G := G) (S := {v}) (c := c') (u := z) hdeg
    have h2 := hout z hz
    omega
  obtain ⟨w1, w2, hw1, hw2, hN⟩ : ∃ w1 w2, G.Adj v w1 ∧ G.Adj v w2 ∧
      ∀ z, G.Adj v z → z = w1 ∨ z = w2 := by
    rcases hv with hv | hv
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at hv
      obtain ⟨w1, hw1⟩ := hv
      have hmem : ∀ z, G.Adj v z ↔ z = w1 := fun z => by
        rw [← SimpleGraph.mem_neighborFinset, hw1, Finset.mem_singleton]
      exact ⟨w1, w1, (hmem w1).2 rfl, (hmem w1).2 rfl, fun z hz => Or.inl ((hmem z).1 hz)⟩
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_two] at hv
      obtain ⟨w1, w2, -, hw⟩ := hv
      have hmem : ∀ z, G.Adj v z ↔ z = w1 ∨ z = w2 := fun z => by
        rw [← SimpleGraph.mem_neighborFinset, hw, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨w1, w2, (hmem w1).2 (Or.inl rfl), (hmem w2).2 (Or.inr rfl),
        fun z hz => (hmem z).1 hz⟩
  have hBv : B G {v} c' v ⊆ A G {v} c' w1 ∪ A G {v} c' w2 := by
    intro k hk
    obtain ⟨z, hz, hkz⟩ := Finset.mem_biUnion.1 hk
    rcases hN z (mem_out.1 hz).1 with rfl | rfl
    · exact Finset.mem_union_left _ hkz
    · exact Finset.mem_union_right _ hkz
  have hFB : ∀ x y, G.Adj v x → G.Adj v y → (∀ z, G.Adj v z → z = x ∨ z = y) →
      FB G {v} c' s(v, x) ⊆ B G {v} c' x ∪ A G {v} c' y := by
    intro x y hx hy hxy k hk
    rcases Finset.mem_union.1 hk with hk | hk
    · obtain ⟨z, hz, hkz⟩ := Finset.mem_biUnion.1 hk
      rcases hxy z (mem_out.1 hz).1 with rfl | rfl
      · exact Finset.mem_union_left _ (A_sub_B (hnS _ hx) hkz)
      · exact Finset.mem_union_right _ hkz
    · exact Finset.mem_union_left _ hk
  obtain ⟨k1, hk1, -⟩ := pick (B G {v} c' w1 ∪ A G {v} c' w2) [] (by
    have := Finset.card_union_le (B G {v} c' w1) (A G {v} c' w2)
    have := hB w1 hw1
    have := hA w2 hw2
    simp only [List.length_nil]
    omega)
  obtain ⟨k2, hk2, hk21⟩ := pick (B G {v} c' w2 ∪ A G {v} c' w1) [k1] (by
    have := Finset.card_union_le (B G {v} c' w2) (A G {v} c' w1)
    have := hB w2 hw2
    have := hA w1 hw1
    simp only [List.length_cons, List.length_nil]
    omega)
  refine bridge c' hc' [(s(v, w1), k1), (s(v, w2), k2)] ?_ ?_ ?_
  · intro a b hab ha
    rw [Finset.mem_singleton] at ha
    subst ha
    rcases hN b hab with rfl | rfl
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact fun h => hk1 (hFB w1 w2 hw1 hw2 hN h)
    · exact fun h => hk2 (hFB w2 w1 hw2 hw1 (fun z hz => (hN z hz).symm) h)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    intro h
    simp at hk21
    exact absurd h.symm hk21
