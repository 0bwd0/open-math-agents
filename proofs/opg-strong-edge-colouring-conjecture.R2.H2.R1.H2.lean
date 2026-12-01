import OMAReductions.R_opg_strong_edge_colouring_conjecture_R2_H2_R1
import Mathlib

/-!
# Strong edge colouring: extension at a triangle or a cycle of length four

Credit: @mht77

This proves step `H2` of `opg-strong-edge-colouring-conjecture.R2.H2.R1`: if every vertex of a
finite graph `G` has degree `0` or `3`, `G` contains a triangle or a cycle of length `4`, and
every graph of maximum degree at most `3` with fewer edges has a strong edge-colouring with `10`
colours, then so has `G`.

Literature. The statement is part of a known theorem: P. Horák, H. Qing, W. T. Trotter, Induced
matchings in cubic graphs, J. Graph Theory 17 (1993), Cases 1 and 2 of the proof of the Theorem
(consulted). As there, the edges at the short cycle are removed, the rest is coloured, and the
removed edges are coloured from their lists of free colours, by Hall's theorem where needed. For
the cycle of length four the route differs: when two opposite pendant vertices are distinct and
not adjacent, an auxiliary edge between them is added to the smaller graph, and its colour is
reused on both pendant edges; together with induction on the number of edges this replaces their
direct Hall argument.

What is formalized. The first part is the toolkit of the step `H1` (strong colourings of all
pairs, the graph `cut G S`, the colour sets `A`, `B`, `FB` and the extension lemma `bridge`).
The second part adds: `join H p q` (the graph `H` with the pair `pq` added), the effect of an
auxiliary edge (`aux_notin`), the intersection bound for adjacent pendant vertices (`A_inter`),
two forms of Hall's theorem for lists of colours (`hall2`, `hallC`), the extension lemma
`finish2` for a list of edges with prescribed shared colours plus a family with distinct
colours, the configuration `Sq4` of a cycle of length four with its pendant vertices, and one
lemma per case.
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

namespace OMA.SE

open OMA.S_opg_strong_edge_colouring_conjecture

lemma L_card {F K : Finset (Fin 10)} {n m s : ℕ} (hF : F.card ≤ n) (hK : K.card ≤ m)
    (h : n + m + s ≤ 10) : s ≤ (Fᶜ \ K).card := by
  have hsub : (Finset.univ : Finset (Fin 10)) ⊆ F ∪ K ∪ (Fᶜ \ K) := fun k _ => by
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
    tauto
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (F ∪ K) (Fᶜ \ K)
  have h3 := Finset.card_union_le F K
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

lemma L_union {F F' K : Finset (Fin 10)} {n m s : ℕ} (hF : (F ∩ F').card ≤ n)
    (hK : K.card ≤ m) (h : n + m + s ≤ 10) : s ≤ ((Fᶜ \ K) ∪ (F'ᶜ \ K)).card :=
  (L_card hF hK h).trans (Finset.card_le_card fun k hk => by
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_inter] at hk ⊢
    tauto)

lemma L_union4 {F1 F2 F3 F4 K : Finset (Fin 10)} {n m s : ℕ}
    (hF : (F1 ∩ F2 ∩ F3 ∩ F4).card ≤ n) (hK : K.card ≤ m) (h : n + m + s ≤ 10) :
    s ≤ ((F1ᶜ \ K) ∪ (F2ᶜ \ K) ∪ (F3ᶜ \ K) ∪ (F4ᶜ \ K)).card :=
  (L_card hF hK h).trans (Finset.card_le_card fun k hk => by
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_inter] at hk ⊢
    tauto)

lemma inter2_card {F1 F2 X Y Z W : Finset (Fin 10)} (h1 : F1 ⊆ X ∪ Y) (h2 : F2 ⊆ Y ∪ Z)
    (hW : X ∩ Z ⊆ W) : (F1 ∩ F2).card ≤ Y.card + W.card := by
  refine (Finset.card_le_card fun k hk => ?_).trans (Finset.card_union_le Y W)
  rw [Finset.mem_inter] at hk
  have k1 := Finset.mem_union.1 (h1 hk.1)
  have k2 := Finset.mem_union.1 (h2 hk.2)
  rw [Finset.mem_union]
  by_cases hy : k ∈ Y
  · exact Or.inl hy
  · exact Or.inr (hW (Finset.mem_inter.2 ⟨k1.resolve_right hy, k2.resolve_left hy⟩))

lemma inter4_card {F1 F2 F3 F4 P1 P2 P3 P4 W1 W2 : Finset (Fin 10)} (h1 : F1 ⊆ P1 ∪ P2)
    (h2 : F2 ⊆ P2 ∪ P3) (h3 : F3 ⊆ P3 ∪ P4) (h4 : F4 ⊆ P4 ∪ P1) (hW1 : P1 ∩ P3 ⊆ W1)
    (hW2 : P2 ∩ P4 ⊆ W2) : (F1 ∩ F2 ∩ F3 ∩ F4).card ≤ W1.card + W2.card := by
  refine (Finset.card_le_card fun k hk => ?_).trans (Finset.card_union_le W1 W2)
  simp only [Finset.mem_inter] at hk
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hk
  have q1 := Finset.mem_union.1 (h1 k1)
  have q2 := Finset.mem_union.1 (h2 k2)
  have q3 := Finset.mem_union.1 (h3 k3)
  have q4 := Finset.mem_union.1 (h4 k4)
  rw [Finset.mem_union]
  by_cases p1 : k ∈ P1
  · by_cases p3 : k ∈ P3
    · exact Or.inl (hW1 (Finset.mem_inter.2 ⟨p1, p3⟩))
    · exact Or.inr (hW2 (Finset.mem_inter.2 ⟨q2.resolve_right p3, q3.resolve_left p3⟩))
  · exact Or.inr (hW2 (Finset.mem_inter.2 ⟨q1.resolve_left p1, q4.resolve_right p1⟩))

lemma union_le {k l : ℕ} (tb : Fin k → Finset (Fin 10)) (ts : Fin l → Finset (Fin 10))
    (T : Finset (Fin 10)) (hT : ∀ x ∈ T, (∃ i, x ∈ tb i) ∨ ∃ j, x ∈ ts j) :
    T.card ≤ (Finset.univ.biUnion (Sum.elim tb ts)).card :=
  Finset.card_le_card fun x hx => by
    rcases hT x hx with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact Finset.mem_biUnion.2 ⟨Sum.inl i, Finset.mem_univ _, hi⟩
    · exact Finset.mem_biUnion.2 ⟨Sum.inr j, Finset.mem_univ _, hj⟩

lemma only_inr {k l : ℕ} (s : Finset (Fin k ⊕ Fin l)) (h : ∀ i, Sum.inl i ∉ s) :
    s.card ≤ l := by
  have hsub : s ⊆ Finset.univ.image Sum.inr := fun x hx => by
    cases x with
    | inl i => exact absurd hx (h i)
    | inr j => exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Hall's theorem for two kinds of lists: the lists `tb i` are long, the lists `ts j` are
short but there are few of them, and the union of all lists is large enough. -/
lemma hall2 {k l : ℕ} (tb : Fin k → Finset (Fin 10)) (ts : Fin l → Finset (Fin 10))
    (m s0 : ℕ) (hm : k + l ≤ m + 1) (hb : ∀ i, m ≤ (tb i).card) (hs : ∀ j, s0 ≤ (ts j).card)
    (hl : l ≤ s0) (hall : k + l ≤ (Finset.univ.biUnion (Sum.elim tb ts)).card) :
    ∃ g : Fin k ⊕ Fin l → Fin 10, Function.Injective g ∧ ∀ i, g i ∈ Sum.elim tb ts i := by
  classical
  refine (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 fun s => ?_
  have hu : (Finset.univ : Finset (Fin k ⊕ Fin l)).card = k + l := by simp
  by_cases hsu : s = Finset.univ
  · rw [hsu, hu]
    exact hall
  have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hsu)
  by_cases hin : ∃ i, Sum.inl i ∈ s
  · obtain ⟨i, hi⟩ := hin
    have h1 : (tb i).card ≤ (s.biUnion (Sum.elim tb ts)).card :=
      Finset.card_le_card (Finset.subset_biUnion_of_mem (Sum.elim tb ts) hi)
    have h2 := hb i
    omega
  · push Not at hin
    have hcs := only_inr s hin
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · cases x with
      | inl i => exact absurd hx (hin i)
      | inr j =>
        have h1 : (ts j).card ≤ (s.biUnion (Sum.elim tb ts)).card :=
          Finset.card_le_card (Finset.subset_biUnion_of_mem (Sum.elim tb ts) hx)
        have h2 := hs j
        omega

/-- Hall's theorem for four cycle lists and four pendant lists. -/
lemma hallC (tb ts : Fin 4 → Finset (Fin 10)) (hb : ∀ i, 6 ≤ (tb i).card)
    (hs : ∀ j, 4 ≤ (ts j).card) (h01 : 7 ≤ (tb 0 ∪ tb 1).card) (h23 : 7 ≤ (tb 2 ∪ tb 3).card)
    (hall : 8 ≤ (Finset.univ.biUnion tb).card) :
    ∃ g : Fin 4 ⊕ Fin 4 → Fin 10, Function.Injective g ∧ ∀ i, g i ∈ Sum.elim tb ts i := by
  classical
  refine (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 fun s => ?_
  have hu : (Finset.univ : Finset (Fin 4 ⊕ Fin 4)).card = 8 := by simp
  have hsb : ∀ i, Sum.inl i ∈ s → (tb i).card ≤ (s.biUnion (Sum.elim tb ts)).card :=
    fun i hi => Finset.card_le_card (Finset.subset_biUnion_of_mem (Sum.elim tb ts) hi)
  by_cases hsu : s = Finset.univ
  · subst hsu
    rw [hu]
    refine hall.trans (Finset.card_le_card fun x hx => ?_)
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hx
    exact Finset.mem_biUnion.2 ⟨Sum.inl i, Finset.mem_univ _, hi⟩
  have hlt : s.card < 8 := by
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hsu)
    omega
  by_cases hin : ∃ i, Sum.inl i ∈ s
  · obtain ⟨i, hi⟩ := hin
    by_cases h6 : s.card ≤ 6
    · have := hb i
      have := hsb i hi
      omega
    · have hpair : (Sum.inl 0 ∈ s ∧ Sum.inl 1 ∈ s) ∨ (Sum.inl 2 ∈ s ∧ Sum.inl 3 ∈ s) := by
        by_contra hcon
        push Not at hcon
        obtain ⟨x, hx, hxs⟩ : ∃ x : Fin 4, (x = 0 ∨ x = 1) ∧ Sum.inl x ∉ s := by
          by_cases h0 : Sum.inl 0 ∈ s
          · exact ⟨1, Or.inr rfl, hcon.1 h0⟩
          · exact ⟨0, Or.inl rfl, h0⟩
        obtain ⟨y, hy, hys⟩ : ∃ y : Fin 4, (y = 2 ∨ y = 3) ∧ Sum.inl y ∉ s := by
          by_cases h2 : Sum.inl 2 ∈ s
          · exact ⟨3, Or.inr rfl, hcon.2 h2⟩
          · exact ⟨2, Or.inl rfl, h2⟩
        have hxy : (Sum.inl x : Fin 4 ⊕ Fin 4) ≠ Sum.inl y := by
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
        have hsub : s ⊆ (Finset.univ.erase (Sum.inl x)).erase (Sum.inl y) := fun z hz =>
          Finset.mem_erase.2 ⟨fun e => hys (e ▸ hz),
            Finset.mem_erase.2 ⟨fun e => hxs (e ▸ hz), Finset.mem_univ _⟩⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxy.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), hu] at h1
        omega
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := Finset.card_le_card (Finset.union_subset
          (Finset.subset_biUnion_of_mem (Sum.elim tb ts) h1)
          (Finset.subset_biUnion_of_mem (Sum.elim tb ts) h2))
        exact (show s.card ≤ 7 by omega).trans (h01.trans this)
      · have := Finset.card_le_card (Finset.union_subset
          (Finset.subset_biUnion_of_mem (Sum.elim tb ts) h1)
          (Finset.subset_biUnion_of_mem (Sum.elim tb ts) h2))
        exact (show s.card ≤ 7 by omega).trans (h23.trans this)
  · push Not at hin
    have hcs := only_inr s hin
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · cases x with
      | inl i => exact absurd hx (hin i)
      | inr j =>
        have h1 : (ts j).card ≤ (s.biUnion (Sum.elim tb ts)).card :=
          Finset.card_le_card (Finset.subset_biUnion_of_mem (Sum.elim tb ts) hx)
        have h2 := hs j
        omega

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

/-- Two pairs, each conflicting with the other one only, sharing one colour. -/
lemma pw2 {G : SimpleGraph V} {e1 e2 : Sym2 V} {k : Fin 10} (h : ¬ Conf G e1 e2) :
    [(e1, k), (e2, k)].Pairwise fun p q => p.2 = q.2 → p.1 = q.1 ∨ ¬ Conf G p.1 q.1 := by
  refine List.Pairwise.cons (fun q hq _ => ?_) (List.Pairwise.cons (fun q hq => ?_)
    List.Pairwise.nil)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact Or.inr h
  · simp at hq

lemma pw4 {G : SimpleGraph V} {e1 e2 e3 e4 : Sym2 V} {k1 k2 : Fin 10} (hk : k1 ≠ k2)
    (h12 : ¬ Conf G e1 e2) (h34 : ¬ Conf G e3 e4) :
    [(e1, k1), (e2, k1), (e3, k2), (e4, k2)].Pairwise
      fun p q => p.2 = q.2 → p.1 = q.1 ∨ ¬ Conf G p.1 q.1 := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (pw2 h34))
  · intro q hq heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Or.inr h12
    · exact absurd heq hk
    · exact absurd heq hk
  · intro q hq heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact absurd heq hk
    · exact absurd heq hk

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

lemma out3 {v x y u : V} (h : ∀ z, G.Adj v z → z = x ∨ z = y ∨ z = u) (hx : x ∈ S)
    (hy : y ∈ S) : ∀ z, G.Adj v z → z ∉ S → z = u := fun z hz hzS => by
  rcases h z hz with e | e | e
  · exact (hzS (e ▸ hx)).elim
  · exact (hzS (e ▸ hy)).elim
  · exact e

lemma pend_sub {col : Sym2 V → Fin 10} {v u : V} (hout : ∀ z, G.Adj v z → z ∉ S → z = u)
    (hu : u ∉ S) : FB G S col s(v, u) ⊆ B G S col u := by
  rw [FB_mk]
  exact Finset.union_subset ((B_sub_A hout).trans (A_sub_B hu)) subset_rfl

lemma pend_card (hdeg : ∀ x, G.degree x ≤ 3) {col : Sym2 V → Fin 10} {v u : V}
    (hout : ∀ z, G.Adj v z → z ∉ S → z = u) (hu : u ∉ S) :
    (FB G S col s(v, u)).card ≤ (out G S u).card * 3 :=
  (Finset.card_le_card (pend_sub hout hu)).trans (B_card_le hdeg)

lemma cyc_sub {col : Sym2 V → Fin 10} {v w v' w' : V}
    (hv : ∀ z, G.Adj v z → z ∉ S → z = v') (hw : ∀ z, G.Adj w z → z ∉ S → z = w') :
    FB G S col s(v, w) ⊆ A G S col v' ∪ A G S col w' := by
  rw [FB_mk]
  exact Finset.union_subset_union (B_sub_A hv) (B_sub_A hw)

lemma cyc_card {col : Sym2 V → Fin 10} {v w v' w' : V}
    (hv : ∀ z, G.Adj v z → z ∉ S → z = v') (hw : ∀ z, G.Adj w z → z ∉ S → z = w') :
    (FB G S col s(v, w)).card ≤ (out G S v').card + (out G S w').card :=
  (Finset.card_le_card (cyc_sub hv hw)).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add A_card_le A_card_le))

lemma pend_out (hdeg : ∀ x, G.degree x ≤ 3) {u v : V} (h : G.Adj u v) (hv : v ∈ S) :
    (out G S u).card ≤ 2 := by
  have := out_card_add_one_le h hv
  have := hdeg u
  omega

lemma out_le_one (hdeg : ∀ x, G.degree x ≤ 3) {u v w : V} (hv : G.Adj u v) (hw : G.Adj u w)
    (hvw : v ≠ w) (hvS : v ∈ S) (hwS : w ∈ S) : (out G S u).card ≤ 1 := by
  have hsub : out G S u ⊆ ((G.neighborFinset u).erase v).erase w := fun z hz => by
    obtain ⟨hz1, hz2⟩ := mem_out.1 hz
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨fun e => hz2 (e ▸ hwS), fun e => hz2 (e ▸ hvS), hz1⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (by simp [hw, Ne.symm hvw]), Finset.card_erase_of_mem
    (by simpa using hv), SimpleGraph.card_neighborFinset_eq_degree] at h1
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

/-- At adjacent vertices outside `S`, two cut edges of the same colour are the edge `pq`. -/
lemma A_inter {col : Sym2 V → Fin 10} (hc : Strong (cut G S) col) {p q : V} (h : G.Adj p q)
    (hp : p ∉ S) (hq : q ∉ S) : A G S col p ∩ A G S col q ⊆ {col s(p, q)} := by
  intro k hk
  rw [Finset.mem_inter] at hk
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hk.1
  obtain ⟨t, ht, hzt⟩ := Finset.mem_image.1 hk.2
  obtain ⟨hpz, hzS⟩ := mem_out.1 hz
  obtain ⟨hqt, htS⟩ := mem_out.1 ht
  rw [Finset.mem_singleton]
  by_cases he : s(q, t) = s(p, z)
  · rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd h1.symm (G.ne_of_adj h)
    · rw [← h1]
  · exact absurd hzt (hc s(q, t) (show (cut G S).Adj q t from ⟨hqt, hq, htS⟩) s(p, z)
      (show (cut G S).Adj p z from ⟨hpz, hp, hzS⟩) he
      ⟨q, Sym2.mem_mk_left _ _, p, Sym2.mem_mk_left _ _, Or.inr ⟨h.symm, hq, hp⟩⟩)

/-- The edge `e` is listed in `l0` or in one of the families `eb`, `es`. -/
def Cov (l0 : List (Sym2 V × Fin 10)) {k l : ℕ} (eb : Fin k → Sym2 V) (es : Fin l → Sym2 V)
    (e : Sym2 V) : Prop :=
  (∃ p ∈ l0, p.1 = e) ∨ (∃ i, eb i = e) ∨ ∃ j, es j = e

/-- Extension of a strong colouring of `cut G S` by a list `l0` of pairs (edge, colour) whose
colours lie in `K`, and an injectively coloured family of edges whose colours avoid `K`. -/
theorem finish2 {k l : ℕ} (col : Sym2 V → Fin 10) (hc : Strong (cut G S) col)
    (K : Finset (Fin 10)) (l0 : List (Sym2 V × Fin 10)) (eb : Fin k → Sym2 V)
    (es : Fin l → Sym2 V) (hres : ∀ x y, G.Adj x y → x ∈ S → Cov l0 eb es s(x, y))
    (hK : ∀ p ∈ l0, p.2 ∈ K) (h0 : ∀ p ∈ l0, p.2 ∉ FB G S col p.1)
    (h00 : l0.Pairwise fun p q => p.2 = q.2 → p.1 = q.1 ∨ ¬ Conf G p.1 q.1)
    (hg : ∃ g : Fin k ⊕ Fin l → Fin 10, Function.Injective g ∧
      ∀ i, g i ∈ Sum.elim (fun i => (FB G S col (eb i))ᶜ \ K)
        (fun j => (FB G S col (es j))ᶜ \ K) i) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  obtain ⟨g, hg, hgL⟩ := hg
  have hgL' : ∀ i, g i ∉ FB G S col (Sum.elim eb es i) ∧ g i ∉ K := fun i => by
    have := hgL i
    cases i <;> exact ⟨Finset.mem_compl.1 (Finset.mem_sdiff.1 this).1, (Finset.mem_sdiff.1 this).2⟩
  refine bridge col hc
    (l0 ++ (Finset.univ : Finset (Fin k ⊕ Fin l)).toList.map fun i => (Sum.elim eb es i, g i))
    ?_ ?_ ?_
  · intro x y hxy hx
    rcases hres x y hxy hx with ⟨p, hp, hpe⟩ | ⟨i, hi⟩ | ⟨j, hj⟩
    · exact ⟨p, List.mem_append_left _ hp, hpe⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_map.2
        ⟨Sum.inl i, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩), hi⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_map.2
        ⟨Sum.inr j, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩), hj⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h0 p hp
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
      exact (hgL' i).1
  · refine List.pairwise_append.2 ⟨h00, List.pairwise_map.2 (List.Pairwise.imp
      (fun hij heq => absurd (hg heq) hij) (Finset.nodup_toList _)), ?_⟩
    intro p hp q hq heq
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
    exact absurd (hK p hp) (by rw [heq]; exact (hgL' i).2)

/-- A cycle `abcd` of length four in a graph with all degrees `0` or `3`, its pendant vertices
`a' b' c' d'` outside `S = {a, b, c, d}`, and no chord. -/
structure Sq4 (G : SimpleGraph V) (S : Finset V) (a b c d a' b' c' d' : V) : Prop where
  mem : ∀ x, x ∈ S ↔ x = a ∨ x = b ∨ x = c ∨ x = d
  ab : G.Adj a b
  bc : G.Adj b c
  cd : G.Adj c d
  da : G.Adj d a
  pa : G.Adj a a'
  pb : G.Adj b b'
  pc : G.Adj c c'
  pd : G.Adj d d'
  na : ∀ z, G.Adj a z → z = b ∨ z = d ∨ z = a'
  nb : ∀ z, G.Adj b z → z = c ∨ z = a ∨ z = b'
  nc : ∀ z, G.Adj c z → z = d ∨ z = b ∨ z = c'
  nd : ∀ z, G.Adj d z → z = a ∨ z = c ∨ z = d'
  oa : a' ∉ S
  ob : b' ∉ S
  oc : c' ∉ S
  od : d' ∉ S
  nac : ¬ G.Adj a c
  nbd : ¬ G.Adj b d
  ac : a ≠ c
  bd : b ≠ d

namespace Sq4

variable {a b c d a' b' c' d' : V}

lemma rot (h : Sq4 G S a b c d a' b' c' d') : Sq4 G S b c d a b' c' d' a' :=
  ⟨fun x => by rw [h.mem x]; tauto, h.bc, h.cd, h.da, h.ab, h.pb, h.pc, h.pd, h.pa,
    h.nb, h.nc, h.nd, h.na, h.ob, h.oc, h.od, h.oa, h.nbd, fun e => h.nac e.symm, h.bd,
    h.ac.symm⟩

lemma sa (h : Sq4 G S a b c d a' b' c' d') : a ∈ S := (h.mem a).2 (Or.inl rfl)
lemma sb (h : Sq4 G S a b c d a' b' c' d') : b ∈ S := (h.mem b).2 (Or.inr (Or.inl rfl))
lemma sc (h : Sq4 G S a b c d a' b' c' d') : c ∈ S :=
  (h.mem c).2 (Or.inr (Or.inr (Or.inl rfl)))
lemma sd (h : Sq4 G S a b c d a' b' c' d') : d ∈ S :=
  (h.mem d).2 (Or.inr (Or.inr (Or.inr rfl)))

lemma outa (h : Sq4 G S a b c d a' b' c' d') : ∀ z, G.Adj a z → z ∉ S → z = a' :=
  out3 h.na h.sb h.sd

lemma fa (h : Sq4 G S a b c d a' b' c' d') (col : Sym2 V → Fin 10) :
    FB G S col s(a, a') ⊆ B G S col a' := pend_sub h.outa h.oa

lemma eab (h : Sq4 G S a b c d a' b' c' d') (col : Sym2 V → Fin 10) :
    FB G S col s(a, b) ⊆ A G S col a' ∪ A G S col b' := cyc_sub h.outa h.rot.outa

lemma oa2 (h : Sq4 G S a b c d a' b' c' d') (hdeg : ∀ x, G.degree x ≤ 3) :
    (out G S a').card ≤ 2 := pend_out hdeg h.pa.symm h.sa

lemma fa_card (h : Sq4 G S a b c d a' b' c' d') (hdeg : ∀ x, G.degree x ≤ 3)
    (col : Sym2 V → Fin 10) : (FB G S col s(a, a')).card ≤ (out G S a').card * 3 :=
  pend_card hdeg h.outa h.oa

lemma eab_card (h : Sq4 G S a b c d a' b' c' d') (col : Sym2 V → Fin 10) :
    (FB G S col s(a, b)).card ≤ (out G S a').card + (out G S b').card :=
  cyc_card h.outa h.rot.outa

lemma cover (h : Sq4 G S a b c d a' b' c' d') (x y : V) (hxy : G.Adj x y) (hx : x ∈ S) :
    s(x, y) = s(a, a') ∨ s(x, y) = s(b, b') ∨ s(x, y) = s(c, c') ∨ s(x, y) = s(d, d') ∨
      s(x, y) = s(a, b) ∨ s(x, y) = s(b, c) ∨ s(x, y) = s(c, d) ∨ s(x, y) = s(d, a) := by
  have key : (x = a ∧ (y = b ∨ y = d ∨ y = a')) ∨ (x = b ∧ (y = c ∨ y = a ∨ y = b')) ∨
      (x = c ∧ (y = d ∨ y = b ∨ y = c')) ∨ (x = d ∧ (y = a ∨ y = c ∨ y = d')) := by
    rcases (h.mem x).1 hx with e | e | e | e
    · exact Or.inl ⟨e, h.na y (e ▸ hxy)⟩
    · exact Or.inr (Or.inl ⟨e, h.nb y (e ▸ hxy)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e, h.nc y (e ▸ hxy)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨e, h.nd y (e ▸ hxy)⟩))
  rcases key with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ <;>
    (repeat (first | (left; first | rfl | exact Sym2.eq_swap) | right)) <;>
    first | rfl | exact Sym2.eq_swap

lemma nconf (h : Sq4 G S a b c d a' b' c' d') (hne : a' ≠ c') (hn : ¬ G.Adj a' c') :
    ¬ Conf G s(a, a') s(c, c') := by
  rintro ⟨x, hx, y, hy, hxy⟩
  rcases Sym2.mem_iff.1 hx with hx | hx <;> rcases Sym2.mem_iff.1 hy with hy | hy <;>
    rw [hx, hy] at hxy <;> rcases hxy with e | e
  · exact h.ac e
  · exact h.nac e
  · exact h.oc (e ▸ h.sa)
  · rcases h.na _ e with e' | e' | e'
    · exact h.oc (e' ▸ h.sb)
    · exact h.oc (e' ▸ h.sd)
    · exact hne e'.symm
  · exact h.oa (e ▸ h.sc)
  · rcases h.nc _ e.symm with e' | e' | e'
    · exact h.oa (e' ▸ h.sd)
    · exact h.oa (e' ▸ h.sb)
    · exact hne e'
  · exact hne e
  · exact hn e

lemma R (h : Sq4 G S a b c d a' b' c' d') :
    ∀ e ∈ ({s(a, b), s(b, c), s(c, d)} : Finset (Sym2 V)), e ∈ G.edgeSet ∧ ∃ x ∈ e, x ∈ S := by
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨h.ab, a, Sym2.mem_mk_left _ _, h.sa⟩
  · exact ⟨h.bc, b, Sym2.mem_mk_left _ _, h.sb⟩
  · exact ⟨h.cd, c, Sym2.mem_mk_left _ _, h.sc⟩

lemma R_card (h : Sq4 G S a b c d a' b' c' d') :
    ({s(a, b), s(b, c), s(c, d)} : Finset (Sym2 V)).card = 3 := by
  refine Finset.card_eq_three.2 ⟨_, _, _, fun e => ?_, fun e => ?_, fun e => ?_, rfl⟩
  · have h1 : a ∈ s(b, c) := e ▸ Sym2.mem_mk_left a b
    rcases Sym2.mem_iff.1 h1 with h2 | h2
    · exact G.ne_of_adj h.ab h2
    · exact h.ac h2
  · have h1 : a ∈ s(c, d) := e ▸ Sym2.mem_mk_left a b
    rcases Sym2.mem_iff.1 h1 with h2 | h2
    · exact h.ac h2
    · exact G.ne_of_adj h.da h2.symm
  · have h1 : b ∈ s(c, d) := e ▸ Sym2.mem_mk_left b c
    rcases Sym2.mem_iff.1 h1 with h2 | h2
    · exact G.ne_of_adj h.bc h2
    · exact h.bd h2

end Sq4

theorem finishQ {a b c d a' b' c' d' : V} (h : Sq4 G S a b c d a' b' c' d') {k l : ℕ}
    (col : Sym2 V → Fin 10) (hc : Strong (cut G S) col) (K : Finset (Fin 10))
    (l0 : List (Sym2 V × Fin 10)) (eb : Fin k → Sym2 V) (es : Fin l → Sym2 V)
    (c1 : Cov l0 eb es s(a, a')) (c2 : Cov l0 eb es s(b, b')) (c3 : Cov l0 eb es s(c, c'))
    (c4 : Cov l0 eb es s(d, d')) (c5 : Cov l0 eb es s(a, b)) (c6 : Cov l0 eb es s(b, c))
    (c7 : Cov l0 eb es s(c, d)) (c8 : Cov l0 eb es s(d, a))
    (hK : ∀ p ∈ l0, p.2 ∈ K) (h0 : ∀ p ∈ l0, p.2 ∉ FB G S col p.1)
    (h00 : l0.Pairwise fun p q => p.2 = q.2 → p.1 = q.1 ∨ ¬ Conf G p.1 q.1)
    (hg : ∃ g : Fin k ⊕ Fin l → Fin 10, Function.Injective g ∧
      ∀ i, g i ∈ Sum.elim (fun i => (FB G S col (eb i))ᶜ \ K)
        (fun j => (FB G S col (es j))ᶜ \ K) i) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c :=
  finish2 col hc K l0 eb es (fun x y hxy hx => by
    rcases h.cover x y hxy hx with e | e | e | e | e | e | e | e <;> rw [e] <;> assumption)
    hK h0 h00 hg

theorem caseT (hdeg : ∀ x, G.degree x ≤ 3) {a b c a' b' c' : V}
    (hS : ∀ x, x ∈ S ↔ x = a ∨ x = b ∨ x = c) (pa : G.Adj a a') (pb : G.Adj b b')
    (pc : G.Adj c c') (na : ∀ z, G.Adj a z → z = b ∨ z = c ∨ z = a')
    (nb : ∀ z, G.Adj b z → z = c ∨ z = a ∨ z = b')
    (nc : ∀ z, G.Adj c z → z = a ∨ z = b ∨ z = c') (oa : a' ∉ S) (ob : b' ∉ S) (oc : c' ∉ S)
    (col : Sym2 V → Fin 10) (hc : Strong (cut G S) col) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  have sa : a ∈ S := (hS a).2 (Or.inl rfl)
  have sb : b ∈ S := (hS b).2 (Or.inr (Or.inl rfl))
  have sc : c ∈ S := (hS c).2 (Or.inr (Or.inr rfl))
  have ua := out3 na sb sc
  have ub := out3 nb sc sa
  have uc := out3 nc sa sb
  have oa2 := pend_out hdeg pa.symm sa
  have ob2 := pend_out hdeg pb.symm sb
  have oc2 := pend_out hdeg pc.symm sc
  have f1 : (FB G S col s(a, a')).card ≤ 6 := by
    have := pend_card hdeg (col := col) ua oa
    omega
  have f2 : (FB G S col s(b, b')).card ≤ 6 := by
    have := pend_card hdeg (col := col) ub ob
    omega
  have f3 : (FB G S col s(c, c')).card ≤ 6 := by
    have := pend_card hdeg (col := col) uc oc
    omega
  have e1 : (FB G S col s(a, b)).card ≤ 4 := by
    have := cyc_card (col := col) ua ub
    omega
  have e2 : (FB G S col s(b, c)).card ≤ 4 := by
    have := cyc_card (col := col) ub uc
    omega
  have e3 : (FB G S col s(c, a)).card ≤ 4 := by
    have := cyc_card (col := col) uc ua
    omega
  have hK : (∅ : Finset (Fin 10)).card ≤ 0 := Finset.card_empty.le
  refine finish2 col hc ∅ [] ![s(a, b), s(b, c), s(c, a)] ![s(a, a'), s(b, b'), s(c, c')] ?_
    (by simp) (by simp) List.Pairwise.nil
    (hall2 _ _ 5 4 (by norm_num) (fun i => ?_) (fun j => ?_) (by norm_num)
      ((L_card e1 hK (by norm_num)).trans (union_le _ _ _ fun x hx => Or.inl ⟨0, hx⟩)))
  · intro x y hxy hx
    rcases (hS x).1 hx with e | e | e
    · subst e
      rcases na y hxy with e | e | e <;> subst e
      · exact Or.inr (Or.inl ⟨0, rfl⟩)
      · exact Or.inr (Or.inl ⟨2, Sym2.eq_swap⟩)
      · exact Or.inr (Or.inr ⟨0, rfl⟩)
    · subst e
      rcases nb y hxy with e | e | e <;> subst e
      · exact Or.inr (Or.inl ⟨1, rfl⟩)
      · exact Or.inr (Or.inl ⟨0, Sym2.eq_swap⟩)
      · exact Or.inr (Or.inr ⟨1, rfl⟩)
    · subst e
      rcases nc y hxy with e | e | e <;> subst e
      · exact Or.inr (Or.inl ⟨2, rfl⟩)
      · exact Or.inr (Or.inl ⟨1, Sym2.eq_swap⟩)
      · exact Or.inr (Or.inr ⟨2, rfl⟩)
  · fin_cases i
    exacts [L_card e1 hK (by norm_num), L_card e2 hK (by norm_num), L_card e3 hK (by norm_num)]
  · fin_cases j
    exacts [L_card f1 hK (by norm_num), L_card f2 hK (by norm_num), L_card f3 hK (by norm_num)]

theorem caseEE (hdeg : ∀ x, G.degree x ≤ 3) {a b c d w y : V} (h : Sq4 G S a b c d w y w y)
    (col : Sym2 V → Fin 10) (hc : Strong (cut G S) col) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  have r := h.rot
  have r2 := r.rot
  have r3 := r2.rot
  have ow : (out G S w).card ≤ 1 := out_le_one hdeg h.pa.symm h.pc.symm h.ac h.sa h.sc
  have oy : (out G S y).card ≤ 1 := out_le_one hdeg h.pb.symm h.pd.symm h.bd h.sb h.sd
  have f1 : (FB G S col s(a, w)).card ≤ 3 := by have := h.fa_card hdeg col; omega
  have f2 : (FB G S col s(b, y)).card ≤ 3 := by have := r.fa_card hdeg col; omega
  have f3 : (FB G S col s(c, w)).card ≤ 3 := by have := r2.fa_card hdeg col; omega
  have f4 : (FB G S col s(d, y)).card ≤ 3 := by have := r3.fa_card hdeg col; omega
  have e1 : (FB G S col s(a, b)).card ≤ 2 := by have := h.eab_card col; omega
  have e2 : (FB G S col s(b, c)).card ≤ 2 := by have := r.eab_card col; omega
  have e3 : (FB G S col s(c, d)).card ≤ 2 := by have := r2.eab_card col; omega
  have e4 : (FB G S col s(d, a)).card ≤ 2 := by have := r3.eab_card col; omega
  have hK : (∅ : Finset (Fin 10)).card ≤ 0 := Finset.card_empty.le
  refine finishQ h col hc ∅ []
    ![s(a, b), s(b, c), s(c, d), s(d, a), s(a, w), s(b, y), s(c, w), s(d, y)]
    (![] : Fin 0 → Sym2 V)
    (Or.inr (Or.inl ⟨4, rfl⟩)) (Or.inr (Or.inl ⟨5, rfl⟩)) (Or.inr (Or.inl ⟨6, rfl⟩))
    (Or.inr (Or.inl ⟨7, rfl⟩)) (Or.inr (Or.inl ⟨0, rfl⟩)) (Or.inr (Or.inl ⟨1, rfl⟩))
    (Or.inr (Or.inl ⟨2, rfl⟩)) (Or.inr (Or.inl ⟨3, rfl⟩)) (by simp) (by simp)
    List.Pairwise.nil
    (hall2 _ _ 7 0 (by norm_num) (fun i => ?_) (fun j => j.elim0) le_rfl
      ((L_card e1 hK (by norm_num)).trans (union_le _ _ _ fun x hx => Or.inl ⟨0, hx⟩)))
  fin_cases i
  exacts [L_card e1 hK (by norm_num), L_card e2 hK (by norm_num), L_card e3 hK (by norm_num),
    L_card e4 hK (by norm_num), L_card f1 hK (by norm_num), L_card f2 hK (by norm_num),
    L_card f3 hK (by norm_num), L_card f4 hK (by norm_num)]

theorem caseEA (hdeg : ∀ x, G.degree x ≤ 3) {a b c d w b' d' : V}
    (h : Sq4 G S a b c d w b' w d') (hbd : G.Adj b' d') (col : Sym2 V → Fin 10)
    (hc : Strong (cut G S) col) : ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  have r := h.rot
  have r2 := r.rot
  have r3 := r2.rot
  have ow : (out G S w).card ≤ 1 := out_le_one hdeg h.pa.symm h.pc.symm h.ac h.sa h.sc
  have ob := r.oa2 hdeg
  have od := r3.oa2 hdeg
  have f1 : (FB G S col s(a, w)).card ≤ 3 := by have := h.fa_card hdeg col; omega
  have f2 : (FB G S col s(b, b')).card ≤ 6 := by have := r.fa_card hdeg col; omega
  have f3 : (FB G S col s(c, w)).card ≤ 3 := by have := r2.fa_card hdeg col; omega
  have f4 : (FB G S col s(d, d')).card ≤ 6 := by have := r3.fa_card hdeg col; omega
  have e1 : (FB G S col s(a, b)).card ≤ 3 := by have := h.eab_card col; omega
  have e2 : (FB G S col s(b, c)).card ≤ 3 := by have := r.eab_card col; omega
  have e3 : (FB G S col s(c, d)).card ≤ 3 := by have := r2.eab_card col; omega
  have e4 : (FB G S col s(d, a)).card ≤ 3 := by have := r3.eab_card col; omega
  have e41 : (FB G S col s(d, a) ∩ FB G S col s(a, b)).card ≤ 2 := by
    have i1 := inter2_card (r3.eab col) (h.eab col) (A_inter hc hbd.symm r3.oa h.ob)
    rw [Finset.card_singleton] at i1
    have := A_card_le (G := G) (S := S) (c := col) (u := w)
    omega
  have hK : (∅ : Finset (Fin 10)).card ≤ 0 := Finset.card_empty.le
  refine finishQ h col hc ∅ []
    ![s(a, b), s(b, c), s(c, d), s(d, a), s(a, w), s(c, w)] ![s(b, b'), s(d, d')]
    (Or.inr (Or.inl ⟨4, rfl⟩)) (Or.inr (Or.inr ⟨0, rfl⟩)) (Or.inr (Or.inl ⟨5, rfl⟩))
    (Or.inr (Or.inr ⟨1, rfl⟩)) (Or.inr (Or.inl ⟨0, rfl⟩)) (Or.inr (Or.inl ⟨1, rfl⟩))
    (Or.inr (Or.inl ⟨2, rfl⟩)) (Or.inr (Or.inl ⟨3, rfl⟩)) (by simp) (by simp)
    List.Pairwise.nil
    (hall2 _ _ 7 4 (by norm_num) (fun i => ?_) (fun j => ?_) (by norm_num)
      ((L_union e41 hK (by norm_num)).trans (union_le _ _ _ fun x hx => ?_)))
  · fin_cases i
    exacts [L_card e1 hK (by norm_num), L_card e2 hK (by norm_num), L_card e3 hK (by norm_num),
      L_card e4 hK (by norm_num), L_card f1 hK (by norm_num), L_card f3 hK (by norm_num)]
  · fin_cases j
    exacts [L_card f2 hK (by norm_num), L_card f4 hK (by norm_num)]
  · rcases Finset.mem_union.1 hx with hx | hx
    · exact Or.inl ⟨3, hx⟩
    · exact Or.inl ⟨0, hx⟩

theorem caseAA (hdeg : ∀ x, G.degree x ≤ 3) {a b c d a' b' c' d' : V}
    (h : Sq4 G S a b c d a' b' c' d') (hac : G.Adj a' c') (hbd : G.Adj b' d')
    (col : Sym2 V → Fin 10) (hc : Strong (cut G S) col) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  have r := h.rot
  have r2 := r.rot
  have r3 := r2.rot
  have oa := h.oa2 hdeg
  have ob := r.oa2 hdeg
  have oc := r2.oa2 hdeg
  have od := r3.oa2 hdeg
  have f1 : (FB G S col s(a, a')).card ≤ 6 := by have := h.fa_card hdeg col; omega
  have f2 : (FB G S col s(b, b')).card ≤ 6 := by have := r.fa_card hdeg col; omega
  have f3 : (FB G S col s(c, c')).card ≤ 6 := by have := r2.fa_card hdeg col; omega
  have f4 : (FB G S col s(d, d')).card ≤ 6 := by have := r3.fa_card hdeg col; omega
  have e1 : (FB G S col s(a, b)).card ≤ 4 := by have := h.eab_card col; omega
  have e2 : (FB G S col s(b, c)).card ≤ 4 := by have := r.eab_card col; omega
  have e3 : (FB G S col s(c, d)).card ≤ 4 := by have := r2.eab_card col; omega
  have e4 : (FB G S col s(d, a)).card ≤ 4 := by have := r3.eab_card col; omega
  have e12 : (FB G S col s(a, b) ∩ FB G S col s(b, c)).card ≤ 3 := by
    have i1 := inter2_card (h.eab col) (r.eab col) (A_inter hc hac h.oa h.oc)
    rw [Finset.card_singleton] at i1
    have := A_card_le (G := G) (S := S) (c := col) (u := b')
    omega
  have e34 : (FB G S col s(c, d) ∩ FB G S col s(d, a)).card ≤ 3 := by
    have i1 := inter2_card (r2.eab col) (r3.eab col) (A_inter hc hac.symm h.oc h.oa)
    rw [Finset.card_singleton] at i1
    have := A_card_le (G := G) (S := S) (c := col) (u := d')
    omega
  have e1234 : (FB G S col s(a, b) ∩ FB G S col s(b, c) ∩ FB G S col s(c, d) ∩
      FB G S col s(d, a)).card ≤ 2 := by
    have i1 := inter4_card (h.eab col) (r.eab col) (r2.eab col) (r3.eab col)
      (A_inter hc hac h.oa h.oc) (A_inter hc hbd h.ob h.od)
    rw [Finset.card_singleton, Finset.card_singleton] at i1
    omega
  have hK : (∅ : Finset (Fin 10)).card ≤ 0 := Finset.card_empty.le
  refine finishQ h col hc ∅ [] ![s(a, b), s(b, c), s(c, d), s(d, a)]
    ![s(a, a'), s(b, b'), s(c, c'), s(d, d')]
    (Or.inr (Or.inr ⟨0, rfl⟩)) (Or.inr (Or.inr ⟨1, rfl⟩)) (Or.inr (Or.inr ⟨2, rfl⟩))
    (Or.inr (Or.inr ⟨3, rfl⟩)) (Or.inr (Or.inl ⟨0, rfl⟩)) (Or.inr (Or.inl ⟨1, rfl⟩))
    (Or.inr (Or.inl ⟨2, rfl⟩)) (Or.inr (Or.inl ⟨3, rfl⟩)) (by simp) (by simp)
    List.Pairwise.nil
    (hallC _ _ (fun i => ?_) (fun j => ?_) (L_union e12 hK (by norm_num))
      (L_union e34 hK (by norm_num))
      ((L_union4 e1234 hK (by norm_num)).trans (Finset.card_le_card fun x hx => ?_)))
  · fin_cases i
    exacts [L_card e1 hK (by norm_num), L_card e2 hK (by norm_num), L_card e3 hK (by norm_num),
      L_card e4 hK (by norm_num)]
  · fin_cases j
    exacts [L_card f1 hK (by norm_num), L_card f2 hK (by norm_num), L_card f3 hK (by norm_num),
      L_card f4 hK (by norm_num)]
  · simp only [Finset.mem_union] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact Finset.mem_biUnion.2 ⟨0, Finset.mem_univ _, hx⟩
    · exact Finset.mem_biUnion.2 ⟨1, Finset.mem_univ _, hx⟩
    · exact Finset.mem_biUnion.2 ⟨2, Finset.mem_univ _, hx⟩
    · exact Finset.mem_biUnion.2 ⟨3, Finset.mem_univ _, hx⟩

theorem caseEF (hdeg : ∀ x, G.degree x ≤ 3) {a b c d w b' d' : V}
    (h : Sq4 G S a b c d w b' w d') (hnc : ¬ Conf G s(b, b') s(d, d'))
    (col : Sym2 V → Fin 10) (hc : Strong (cut G S) col) (δ : Fin 10)
    (hδb : δ ∉ FB G S col s(b, b')) (hδd : δ ∉ FB G S col s(d, d')) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  have r := h.rot
  have r2 := r.rot
  have r3 := r2.rot
  have ow : (out G S w).card ≤ 1 := out_le_one hdeg h.pa.symm h.pc.symm h.ac h.sa h.sc
  have ob := r.oa2 hdeg
  have od := r3.oa2 hdeg
  have f1 : (FB G S col s(a, w)).card ≤ 3 := by have := h.fa_card hdeg col; omega
  have f3 : (FB G S col s(c, w)).card ≤ 3 := by have := r2.fa_card hdeg col; omega
  have e1 : (FB G S col s(a, b)).card ≤ 3 := by have := h.eab_card col; omega
  have e2 : (FB G S col s(b, c)).card ≤ 3 := by have := r.eab_card col; omega
  have e3 : (FB G S col s(c, d)).card ≤ 3 := by have := r2.eab_card col; omega
  have e4 : (FB G S col s(d, a)).card ≤ 3 := by have := r3.eab_card col; omega
  have hK : ({δ} : Finset (Fin 10)).card ≤ 1 := (Finset.card_singleton δ).le
  refine finishQ h col hc {δ} [(s(b, b'), δ), (s(d, d'), δ)]
    ![s(a, b), s(b, c), s(c, d), s(d, a), s(a, w), s(c, w)] (![] : Fin 0 → Sym2 V)
    (Or.inr (Or.inl ⟨4, rfl⟩)) (Or.inl ⟨(s(b, b'), δ), by simp, rfl⟩)
    (Or.inr (Or.inl ⟨5, rfl⟩)) (Or.inl ⟨(s(d, d'), δ), by simp, rfl⟩)
    (Or.inr (Or.inl ⟨0, rfl⟩)) (Or.inr (Or.inl ⟨1, rfl⟩))
    (Or.inr (Or.inl ⟨2, rfl⟩)) (Or.inr (Or.inl ⟨3, rfl⟩)) (by simp) ?_ (pw2 hnc)
    (hall2 _ _ 5 0 (by norm_num) (fun i => ?_) (fun j => j.elim0) le_rfl
      ((L_card e1 hK (by norm_num)).trans (union_le _ _ _ fun x hx => Or.inl ⟨0, hx⟩)))
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hδb
    · exact hδd
  · fin_cases i
    exacts [L_card e1 hK (by norm_num), L_card e2 hK (by norm_num), L_card e3 hK (by norm_num),
      L_card e4 hK (by norm_num), L_card f1 hK (by norm_num), L_card f3 hK (by norm_num)]

theorem caseAF (hdeg : ∀ x, G.degree x ≤ 3) {a b c d a' b' c' d' : V}
    (h : Sq4 G S a b c d a' b' c' d') (hac : G.Adj a' c') (hnc : ¬ Conf G s(b, b') s(d, d'))
    (col : Sym2 V → Fin 10) (hc : Strong (cut G S) col) (δ : Fin 10)
    (hδb : δ ∉ FB G S col s(b, b')) (hδd : δ ∉ FB G S col s(d, d')) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  have r := h.rot
  have r2 := r.rot
  have r3 := r2.rot
  have oa := h.oa2 hdeg
  have ob := r.oa2 hdeg
  have oc := r2.oa2 hdeg
  have od := r3.oa2 hdeg
  have f1 : (FB G S col s(a, a')).card ≤ 6 := by have := h.fa_card hdeg col; omega
  have f3 : (FB G S col s(c, c')).card ≤ 6 := by have := r2.fa_card hdeg col; omega
  have e1 : (FB G S col s(a, b)).card ≤ 4 := by have := h.eab_card col; omega
  have e2 : (FB G S col s(b, c)).card ≤ 4 := by have := r.eab_card col; omega
  have e3 : (FB G S col s(c, d)).card ≤ 4 := by have := r2.eab_card col; omega
  have e4 : (FB G S col s(d, a)).card ≤ 4 := by have := r3.eab_card col; omega
  have e12 : (FB G S col s(a, b) ∩ FB G S col s(b, c)).card ≤ 3 := by
    have i1 := inter2_card (h.eab col) (r.eab col) (A_inter hc hac h.oa h.oc)
    rw [Finset.card_singleton] at i1
    have := A_card_le (G := G) (S := S) (c := col) (u := b')
    omega
  have hK : ({δ} : Finset (Fin 10)).card ≤ 1 := (Finset.card_singleton δ).le
  refine finishQ h col hc {δ} [(s(b, b'), δ), (s(d, d'), δ)]
    ![s(a, b), s(b, c), s(c, d), s(d, a)] ![s(a, a'), s(c, c')]
    (Or.inr (Or.inr ⟨0, rfl⟩)) (Or.inl ⟨(s(b, b'), δ), by simp, rfl⟩)
    (Or.inr (Or.inr ⟨1, rfl⟩)) (Or.inl ⟨(s(d, d'), δ), by simp, rfl⟩)
    (Or.inr (Or.inl ⟨0, rfl⟩)) (Or.inr (Or.inl ⟨1, rfl⟩))
    (Or.inr (Or.inl ⟨2, rfl⟩)) (Or.inr (Or.inl ⟨3, rfl⟩)) (by simp) ?_ (pw2 hnc)
    (hall2 _ _ 5 3 (by norm_num) (fun i => ?_) (fun j => ?_) (by norm_num)
      ((L_union e12 hK (by norm_num)).trans (union_le _ _ _ fun x hx => ?_)))
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hδb
    · exact hδd
  · fin_cases i
    exacts [L_card e1 hK (by norm_num), L_card e2 hK (by norm_num), L_card e3 hK (by norm_num),
      L_card e4 hK (by norm_num)]
  · fin_cases j
    exacts [L_card f1 hK (by norm_num), L_card f3 hK (by norm_num)]
  · rcases Finset.mem_union.1 hx with hx | hx
    · exact Or.inl ⟨0, hx⟩
    · exact Or.inl ⟨1, hx⟩

theorem caseFF2 (hdeg : ∀ x, G.degree x ≤ 3) {a b c d a' b' c' d' : V}
    (h : Sq4 G S a b c d a' b' c' d') (hac : ¬ Conf G s(a, a') s(c, c'))
    (hbd : ¬ Conf G s(b, b') s(d, d')) (col : Sym2 V → Fin 10) (hc : Strong (cut G S) col)
    (γ δ : Fin 10) (hne : γ ≠ δ) (hγa : γ ∉ FB G S col s(a, a')) (hγc : γ ∉ FB G S col s(c, c'))
    (hδb : δ ∉ FB G S col s(b, b')) (hδd : δ ∉ FB G S col s(d, d')) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  have r := h.rot
  have r2 := r.rot
  have r3 := r2.rot
  have oa := h.oa2 hdeg
  have ob := r.oa2 hdeg
  have oc := r2.oa2 hdeg
  have od := r3.oa2 hdeg
  have e1 : (FB G S col s(a, b)).card ≤ 4 := by have := h.eab_card col; omega
  have e2 : (FB G S col s(b, c)).card ≤ 4 := by have := r.eab_card col; omega
  have e3 : (FB G S col s(c, d)).card ≤ 4 := by have := r2.eab_card col; omega
  have e4 : (FB G S col s(d, a)).card ≤ 4 := by have := r3.eab_card col; omega
  have hK : ({γ, δ} : Finset (Fin 10)).card ≤ 2 := Finset.card_le_two
  refine finishQ h col hc {γ, δ} [(s(a, a'), γ), (s(c, c'), γ), (s(b, b'), δ), (s(d, d'), δ)]
    ![s(a, b), s(b, c), s(c, d), s(d, a)] (![] : Fin 0 → Sym2 V)
    (Or.inl ⟨(s(a, a'), γ), by simp, rfl⟩) (Or.inl ⟨(s(b, b'), δ), by simp, rfl⟩)
    (Or.inl ⟨(s(c, c'), γ), by simp, rfl⟩) (Or.inl ⟨(s(d, d'), δ), by simp, rfl⟩)
    (Or.inr (Or.inl ⟨0, rfl⟩)) (Or.inr (Or.inl ⟨1, rfl⟩))
    (Or.inr (Or.inl ⟨2, rfl⟩)) (Or.inr (Or.inl ⟨3, rfl⟩)) (by simp) ?_ (pw4 hne hac hbd)
    (hall2 _ _ 3 0 (by norm_num) (fun i => ?_) (fun j => j.elim0) le_rfl
      ((L_card e1 hK (by norm_num)).trans (union_le _ _ _ fun x hx => Or.inl ⟨0, hx⟩)))
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hγa
    · exact hγc
    · exact hδb
    · exact hδd
  · fin_cases i
    exacts [L_card e1 hK (by norm_num), L_card e2 hK (by norm_num), L_card e3 hK (by norm_num),
      L_card e4 hK (by norm_num)]

theorem caseFF1 (hdeg : ∀ x, G.degree x ≤ 3) {a b c d a' b' c' d' : V}
    (h : Sq4 G S a b c d a' b' c' d') (hac : ¬ Conf G s(a, a') s(c, c'))
    (col : Sym2 V → Fin 10) (hc : Strong (cut G S) col) (γ : Fin 10)
    (hγa : γ ∉ FB G S col s(a, a')) (hγc : γ ∉ FB G S col s(c, c'))
    (hno : ∀ μ, μ ≠ γ → μ ∉ FB G S col s(b, b') → μ ∈ FB G S col s(d, d')) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  have r := h.rot
  have r2 := r.rot
  have r3 := r2.rot
  have oa := h.oa2 hdeg
  have ob := r.oa2 hdeg
  have oc := r2.oa2 hdeg
  have od := r3.oa2 hdeg
  have f2 : (FB G S col s(b, b')).card ≤ 6 := by have := r.fa_card hdeg col; omega
  have f4 : (FB G S col s(d, d')).card ≤ 6 := by have := r3.fa_card hdeg col; omega
  have e1 : (FB G S col s(a, b)).card ≤ 4 := by have := h.eab_card col; omega
  have e2 : (FB G S col s(b, c)).card ≤ 4 := by have := r.eab_card col; omega
  have e3 : (FB G S col s(c, d)).card ≤ 4 := by have := r2.eab_card col; omega
  have e4 : (FB G S col s(d, a)).card ≤ 4 := by have := r3.eab_card col; omega
  have hK : ({γ} : Finset (Fin 10)).card ≤ 1 := (Finset.card_singleton γ).le
  have d1 : 3 ≤ ((FB G S col s(b, b'))ᶜ \ {γ}).card := L_card f2 hK (by norm_num)
  have d2 : 3 ≤ ((FB G S col s(d, d'))ᶜ \ {γ}).card := L_card f4 hK (by norm_num)
  have hdis : (((FB G S col s(b, b'))ᶜ \ {γ}) ∩ ((FB G S col s(d, d'))ᶜ \ {γ})).card = 0 := by
    refine Finset.card_eq_zero.2 (Finset.subset_empty.1 fun x hx => ?_)
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl,
      Finset.mem_singleton] at hx
    exact absurd (hno x hx.1.2 hx.1.1) hx.2.1
  have hu := Finset.card_union_add_card_inter ((FB G S col s(b, b'))ᶜ \ {γ})
    ((FB G S col s(d, d'))ᶜ \ {γ})
  refine finishQ h col hc {γ} [(s(a, a'), γ), (s(c, c'), γ)]
    ![s(a, b), s(b, c), s(c, d), s(d, a)] ![s(b, b'), s(d, d')]
    (Or.inl ⟨(s(a, a'), γ), by simp, rfl⟩) (Or.inr (Or.inr ⟨0, rfl⟩))
    (Or.inl ⟨(s(c, c'), γ), by simp, rfl⟩) (Or.inr (Or.inr ⟨1, rfl⟩))
    (Or.inr (Or.inl ⟨0, rfl⟩)) (Or.inr (Or.inl ⟨1, rfl⟩))
    (Or.inr (Or.inl ⟨2, rfl⟩)) (Or.inr (Or.inl ⟨3, rfl⟩)) (by simp) ?_ (pw2 hac)
    (hall2 _ _ 5 3 (by norm_num) (fun i => ?_) (fun j => ?_) (by norm_num)
      (le_trans ?_ (union_le _ _ (((FB G S col s(b, b'))ᶜ \ {γ}) ∪
        ((FB G S col s(d, d'))ᶜ \ {γ})) fun x hx => ?_)))
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hγa
    · exact hγc
  · fin_cases i
    exacts [L_card e1 hK (by norm_num), L_card e2 hK (by norm_num), L_card e3 hK (by norm_num),
      L_card e4 hK (by norm_num)]
  · fin_cases j
    exacts [d1, d2]
  · omega
  · rcases Finset.mem_union.1 hx with hx | hx
    · exact Or.inr ⟨0, hx⟩
    · exact Or.inr ⟨1, hx⟩

theorem oneFree (hdeg : ∀ x, G.degree x ≤ 3) (IH : IHP G) {a b c d a' b' c' d' : V}
    (h : Sq4 G S a b c d a' b' c' d') (hk : a' = c' ∨ G.Adj a' c') (hbd : b' ≠ d')
    (hn : ¬ G.Adj b' d') : ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  classical
  have r := h.rot
  have r3 := r.rot.rot
  have hsub : ∀ x y, (cut G S).Adj x y → (join (cut G S) b' d').Adj x y :=
    fun _ _ hxy => Or.inl hxy
  obtain ⟨col, hcol⟩ := colour_of IH (join (cut G S) b' d')
    (join_degree _ (fun x => (cut_degree_le' x).trans (hdeg x))
      ((cut_degree_le b').trans (r.oa2 hdeg)) ((cut_degree_le d').trans (r3.oa2 hdeg)))
    _ {s(b', d')} h.R (fun x y hxy => (join_adj hxy).imp id fun e => Finset.mem_singleton.2 e)
    (by rw [h.R_card]; simp)
  have hc : Strong (cut G S) col := hcol.mono hsub
  have hadj : (join (cut G S) b' d').Adj b' d' := Or.inr ⟨hbd, Or.inl ⟨rfl, rfl⟩⟩
  have hδb : col s(b', d') ∉ FB G S col s(b, b') := fun hm =>
    aux_notin hsub hcol hadj hn h.ob (r.fa col hm)
  have hδd : col s(b', d') ∉ FB G S col s(d, d') := fun hm =>
    aux_notin' hsub hcol hadj hn h.od (r3.fa col hm)
  rcases hk with e | e
  · subst e
    exact caseEF hdeg h (r.nconf hbd hn) col hc _ hδb hδd
  · exact caseAF hdeg h e (r.nconf hbd hn) col hc _ hδb hδd

theorem caseFF (hdeg : ∀ x, G.degree x ≤ 3) (IH : IHP G) {a b c d a' b' c' d' : V}
    (h : Sq4 G S a b c d a' b' c' d') (hab' : a' ≠ b') (hbc' : b' ≠ c') (hcd' : c' ≠ d')
    (hda' : d' ≠ a') (hac : a' ≠ c') (hnac : ¬ G.Adj a' c') (hbd : b' ≠ d')
    (hnbd : ¬ G.Adj b' d') : ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  classical
  have r := h.rot
  have r2 := r.rot
  have r3 := r2.rot
  have hH : ∀ x, (join (cut G S) a' c').degree x ≤ 3 :=
    join_degree _ (fun x => (cut_degree_le' x).trans (hdeg x))
      ((cut_degree_le a').trans (h.oa2 hdeg)) ((cut_degree_le c').trans (r2.oa2 hdeg))
  have hb1 : (join (cut G S) a' c').degree b' ≤ 2 :=
    (join_degree_of_ne _ hab'.symm hbc').trans ((cut_degree_le b').trans (r.oa2 hdeg))
  have hd1 : (join (cut G S) a' c').degree d' ≤ 2 :=
    (join_degree_of_ne _ hda' hcd'.symm).trans ((cut_degree_le d').trans (r3.oa2 hdeg))
  have hsub : ∀ x y, (cut G S).Adj x y → (join (join (cut G S) a' c') b' d').Adj x y :=
    fun _ _ hxy => Or.inl (Or.inl hxy)
  have hX : ∀ x y, (join (join (cut G S) a' c') b' d').Adj x y →
      (cut G S).Adj x y ∨ s(x, y) ∈ ({s(a', c'), s(b', d')} : Finset (Sym2 V)) := by
    intro x y hxy
    rcases join_adj hxy with h1 | e
    · rcases join_adj h1 with h2 | e
      · exact Or.inl h2
      · exact Or.inr (by rw [e]; simp)
    · exact Or.inr (by rw [e]; simp)
  obtain ⟨col, hcol⟩ := colour_of IH (join (join (cut G S) a' c') b' d')
    (join_degree _ hH hb1 hd1) _ _ h.R hX
    (by rw [h.R_card]; exact (Finset.card_le_two).trans_lt (by norm_num))
  have hc : Strong (cut G S) col := hcol.mono hsub
  have hA1 : (join (join (cut G S) a' c') b' d').Adj a' c' :=
    Or.inl (Or.inr ⟨hac, Or.inl ⟨rfl, rfl⟩⟩)
  have hA2 : (join (join (cut G S) a' c') b' d').Adj b' d' := Or.inr ⟨hbd, Or.inl ⟨rfl, rfl⟩⟩
  have hγa : col s(a', c') ∉ FB G S col s(a, a') := fun hm =>
    aux_notin hsub hcol hA1 hnac h.oa (h.fa col hm)
  have hγc : col s(a', c') ∉ FB G S col s(c, c') := fun hm =>
    aux_notin' hsub hcol hA1 hnac h.oc (r2.fa col hm)
  have hδb : col s(b', d') ∉ FB G S col s(b, b') := fun hm =>
    aux_notin hsub hcol hA2 hnbd h.ob (r.fa col hm)
  have hδd : col s(b', d') ∉ FB G S col s(d, d') := fun hm =>
    aux_notin' hsub hcol hA2 hnbd h.od (r3.fa col hm)
  have nac := h.nconf hac hnac
  have nbd := r.nconf hbd hnbd
  by_cases hγδ : col s(a', c') = col s(b', d')
  · by_cases hμ : ∃ μ, μ ≠ col s(a', c') ∧ μ ∉ FB G S col s(b, b') ∧ μ ∉ FB G S col s(d, d')
    · obtain ⟨μ, h1, h2, h3⟩ := hμ
      exact caseFF2 hdeg h nac nbd col hc _ μ (Ne.symm h1) hγa hγc h2 h3
    · push Not at hμ
      exact caseFF1 hdeg h nac col hc _ hγa hγc hμ
  · exact caseFF2 hdeg h nac nbd col hc _ _ hγδ hγa hγc hδb hδd

theorem quad (hdeg : ∀ x, G.degree x ≤ 3) (IH : IHP G) {a b c d a' b' c' d' : V}
    (h : Sq4 G S a b c d a' b' c' d') (hab' : a' ≠ b') (hbc' : b' ≠ c') (hcd' : c' ≠ d')
    (hda' : d' ≠ a') : ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  classical
  have hcut : ∃ col : Sym2 V → Fin 10, Strong (cut G S) col :=
    colour_of IH (cut G S) (fun x => (cut_degree_le' x).trans (hdeg x)) _ ∅ h.R
      (fun _ _ hxy => Or.inl hxy) (by rw [h.R_card]; simp)
  by_cases hE1 : a' = c'
  · by_cases hE2 : b' = d'
    · subst hE1 hE2
      obtain ⟨col, hcol⟩ := hcut
      exact caseEE hdeg h col hcol
    · by_cases hA2 : G.Adj b' d'
      · subst hE1
        obtain ⟨col, hcol⟩ := hcut
        exact caseEA hdeg h hA2 col hcol
      · exact oneFree hdeg IH h (Or.inl hE1) hE2 hA2
  · by_cases hA1 : G.Adj a' c'
    · by_cases hE2 : b' = d'
      · subst hE2
        obtain ⟨col, hcol⟩ := hcut
        exact caseEA hdeg h.rot hA1.symm col hcol
      · by_cases hA2 : G.Adj b' d'
        · obtain ⟨col, hcol⟩ := hcut
          exact caseAA hdeg h hA1 hA2 col hcol
        · exact oneFree hdeg IH h (Or.inr hA1) hE2 hA2
    · by_cases hE2 : b' = d'
      · exact oneFree hdeg IH h.rot (Or.inl hE2) (Ne.symm hE1) (fun e => hA1 e.symm)
      · by_cases hA2 : G.Adj b' d'
        · exact oneFree hdeg IH h.rot (Or.inr hA2) (Ne.symm hE1) (fun e => hA1 e.symm)
        · exact caseFF hdeg IH h hab' hbc' hcd' hda' hE1 hA1 hE2 hA2

end OMA.SE

open OMA.SE in
theorem OMA.solution : OMA.R_opg_strong_edge_colouring_conjecture_R2_H2_R1.H2 := by
  intro V _ G _ hreg hcyc IH
  classical
  have hdeg : ∀ v, G.degree v ≤ 3 := fun v => by rcases hreg v with h | h <;> omega
  have h3 : ∀ v w, G.Adj v w → G.degree v = 3 := fun v w hvw =>
    (hreg v).resolve_left fun h0 => by
      have := (G.degree_pos_iff_exists_adj v).2 ⟨w, hvw⟩
      omega
  by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
    obtain ⟨a', pa, a'b, a'c, na⟩ := third (h3 a b hab) hab hca.symm (G.ne_of_adj hbc)
    obtain ⟨b', pb, b'c, b'a, nb⟩ := third (h3 b c hbc) hbc hab.symm (G.ne_of_adj hca)
    obtain ⟨c', pc, c'a, c'b, nc⟩ := third (h3 c a hca) hca hbc.symm (G.ne_of_adj hab)
    have hS : ∀ x, x ∈ ({a, b, c} : Finset V) ↔ x = a ∨ x = b ∨ x = c := fun x => by simp
    have oa : a' ∉ ({a, b, c} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (e | e | e)
      exacts [G.ne_of_adj pa e.symm, a'b e, a'c e]
    have ob : b' ∉ ({a, b, c} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (e | e | e)
      exacts [b'a e, G.ne_of_adj pb e.symm, b'c e]
    have oc : c' ∉ ({a, b, c} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (e | e | e)
      exacts [c'a e, c'b e, G.ne_of_adj pc e.symm]
    have hR : ∀ e ∈ ({s(a, b), s(b, c), s(c, a)} : Finset (Sym2 V)),
        e ∈ G.edgeSet ∧ ∃ x ∈ e, x ∈ ({a, b, c} : Finset V) := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨hab, a, Sym2.mem_mk_left _ _, by simp⟩
      · exact ⟨hbc, b, Sym2.mem_mk_left _ _, by simp⟩
      · exact ⟨hca, c, Sym2.mem_mk_left _ _, by simp⟩
    obtain ⟨col, hcol⟩ := colour_of (S := {a, b, c}) IH (cut G {a, b, c})
      (fun x => (cut_degree_le' x).trans (hdeg x)) _ ∅ hR (fun _ _ hxy => Or.inl hxy)
      (by rw [Finset.card_empty]; exact Finset.card_pos.2 ⟨_, Finset.mem_insert_self _ _⟩)
    exact caseT hdeg hS pa pb pc na nb nc oa ob oc col hcol
  · obtain ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩ := hcyc.resolve_left htri
    have tri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → False :=
      fun x y z h1 h2 h3 => htri ⟨x, y, z, h1, h2, h3⟩
    obtain ⟨a', pa, a'b, a'd, na⟩ := third (h3 a b hab) hab hda.symm hbd
    obtain ⟨b', pb, b'c, b'a, nb⟩ := third (h3 b c hbc) hbc hab.symm hac.symm
    obtain ⟨c', pc, c'd, c'b, nc⟩ := third (h3 c d hcd) hcd hbc.symm hbd.symm
    obtain ⟨d', pd, d'a, d'c, nd⟩ := third (h3 d a hda) hda hcd.symm hac
    have nac : ¬ G.Adj a c := fun e => tri a b c hab hbc e.symm
    have nbd : ¬ G.Adj b d := fun e => tri b c d hbc hcd e.symm
    have hsq : Sq4 G {a, b, c, d} a b c d a' b' c' d' := by
      refine ⟨fun x => by simp, hab, hbc, hcd, hda, pa, pb, pc, pd, na, nb, nc, nd, ?_, ?_, ?_,
        ?_, nac, nbd, hac, hbd⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (e | e | e | e)
        · exact G.ne_of_adj pa e.symm
        · exact a'b e
        · exact nac (by rw [← e]; exact pa)
        · exact a'd e
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (e | e | e | e)
        · exact b'a e
        · exact G.ne_of_adj pb e.symm
        · exact b'c e
        · exact nbd (by rw [← e]; exact pb)
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (e | e | e | e)
        · exact nac (by rw [← e]; exact pc.symm)
        · exact c'b e
        · exact G.ne_of_adj pc e.symm
        · exact c'd e
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (e | e | e | e)
        · exact d'a e
        · exact nbd (by rw [← e]; exact pd.symm)
        · exact d'c e
        · exact G.ne_of_adj pd e.symm
    refine quad hdeg IH hsq (fun e => tri a b a' hab (by rw [e]; exact pb) pa.symm)
      (fun e => tri b c b' hbc (by rw [e]; exact pc) pb.symm)
      (fun e => tri c d c' hcd (by rw [e]; exact pd) pc.symm)
      (fun e => tri d a d' hda (by rw [e]; exact pa) pd.symm)
