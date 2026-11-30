import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H3_R1

/-!
# Short cycles and induced paths in the radius-at-least-three case of Conjecture 133

Write p for the maximum number of vertices in an induced path, r for the
radius, and g for the girth. In the step isolated by @vjdad4m in PR #77555,
a counterexample would require average degree greater than p−r.

For g≥6 and p≥7 we prove that average degree is at most p−3. A longest induced
path in a minimal dense core yields a long induced cycle by taking first return
contacts. In the even case, removing that cycle would preserve strict density.
In the odd case two adjacent vertices of minimum possible degree cannot occur.
Rotating paths around the cycle and extending a high-degree endpoint forces
such a pair. This excludes radius three at girth six or greater.

For g≥w+4 with w≥3, a nonempty induced subgraph of minimum degree d≥3
forces p≥w(d−1)+4. Attachments to the path are separated by at least w.
Equality in the preliminary packing bound yields an induced cycle whose
rotations force a six-cycle. At w=4 the density and radius hypotheses
therefore exclude g≥8 entirely. At w=3 they restrict the girth-seven case.

The first-return method builds on Aravind, Cambie, Cames van Batenburg,
de Joannis de Verclos, Kang and Patel, Structure and Colour in Triangle-Free
Graphs, Lemma 13 (https://arxiv.org/abs/1912.13328).
-/

namespace Graph133RadiusThreeH3R1H2R1Support

namespace Graph133.RadiusThreeDensity

open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Erasing a vertex removes one summand from each relevant degree. -/
lemma degree_erase_add [DecidableEq V] (A : Finset V) {v : V} (hv : v ∈ A) (x : V) :
    (A.filter (G.Adj x)).card = ((A.erase v).filter (G.Adj x)).card +
      (if G.Adj x v then 1 else 0) := by
  simp only [Finset.card_filter]
  exact (A.sum_erase_add (fun z => if G.Adj x z then (1 : ℕ) else 0) hv).symm

/-- Erasing a vertex deletes exactly its incident edges twice from the degree sum. -/
lemma degree_sum_erase_add [DecidableEq V] (A : Finset V) {v : V} (hv : v ∈ A) :
    (∑ x ∈ A, (A.filter (G.Adj x)).card) =
      (∑ x ∈ A.erase v, ((A.erase v).filter (G.Adj x)).card) +
        2 * (A.filter (G.Adj v)).card := by
  have hsum : (∑ x ∈ A.erase v, (A.filter (G.Adj x)).card) =
      (∑ x ∈ A.erase v, ((A.erase v).filter (G.Adj x)).card) +
        ∑ x ∈ A.erase v, (if G.Adj x v then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => degree_erase_add G A hv x)
  have hadj : (∑ x ∈ A.erase v, (if G.Adj x v then 1 else 0 : ℕ)) =
      (A.filter (G.Adj v)).card := by
    calc
      _ = ∑ x ∈ A.erase v, (if G.Adj v x then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : G.Adj x v
        · simp [h, h.symm]
        · have h' : ¬ G.Adj v x := fun hvx => h hvx.symm
          simp [h, h']
      _ = ∑ x ∈ A, (if G.Adj v x then 1 else 0 : ℕ) := by
        simpa [G.irrefl] using (A.sum_erase_add (fun x => if G.Adj v x then (1 : ℕ) else 0) hv)
      _ = (A.filter (G.Adj v)).card := (Finset.card_filter (G.Adj v) A).symm
  rw [← A.sum_erase_add (fun x => (A.filter (G.Adj x)).card) hv, hsum, hadj]
  omega

/-- Handshaking in the ambient graph identifies its total degree with twice its edge count. -/
lemma ambient_degree_sum_eq_twice_edges [Fintype V] :
    (∑ v : V, ((univ : Finset V).filter (G.Adj v)).card) =
      2 * Nat.card G.edgeSet := by
  classical
  have h : ∀ v : V, ((univ : Finset V).filter (G.Adj v)).card = G.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext x
    simp [SimpleGraph.mem_neighborFinset]
  simp_rw [h]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card,
      Nat.card_eq_fintype_card]

end Graph133.RadiusThreeDensity

namespace Graph133.RadiusThreeDensity

open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A strict degree-sum excess has an inclusion-minimal nonempty inducing set. -/
lemma exists_minimal_excess (k : ℕ) (A : Finset V)
    (h : k*A.card < ∑ v ∈ A, (A.filter (G.Adj v)).card) :
    ∃ U : Finset V, U.Nonempty ∧ U ⊆ A ∧
      k*U.card < (∑ v ∈ U, (U.filter (G.Adj v)).card) ∧
      ∀ W : Finset V, W ⊂ U → ¬ k*W.card < ∑ v ∈ W, (W.filter (G.Adj v)).card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have hn : A.Nonempty := by
      by_contra hne
      have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [he] at h
    by_cases hm : ∃ W : Finset V, W ⊂ A ∧
        k*W.card < ∑ v ∈ W, (W.filter (G.Adj v)).card
    · obtain ⟨W, hwA, hw⟩ := hm
      obtain ⟨U, hU, hsub, hexcess, hmin⟩ := ih W hwA hw
      exact ⟨U, hU, hsub.trans hwA.subset, hexcess, hmin⟩
    · exact ⟨A, hn, Subset.rfl, h, fun W hw hW => hm ⟨W, hw, hW⟩⟩

variable [DecidableEq V]

/-- Every vertex of a minimal strict degree-excess inducing set exceeds half the threshold. -/
lemma minimal_excess_min_degree (k : ℕ) (U : Finset V)
    (h : k*U.card < ∑ v ∈ U, (U.filter (G.Adj v)).card)
    (hmin : ∀ W : Finset V, W ⊂ U → ¬ k*W.card < ∑ v ∈ W, (W.filter (G.Adj v)).card) :
    ∀ v ∈ U, k/2+1 ≤ (U.filter (G.Adj v)).card := by
  intro v hv
  by_contra hdeg
  have hd : 2*(U.filter (G.Adj v)).card ≤ k := by omega
  have hc : (U.erase v).card+1 = U.card := by
    rw [Finset.card_erase_of_mem hv]
    have := Finset.card_pos.mpr (show U.Nonempty from ⟨v, hv⟩)
    omega
  have hmul : k*U.card = k*(U.erase v).card+k := by
    rw [← hc]
    ring
  have hm := degree_sum_erase_add G U hv
  have hs : k*(U.erase v).card <
      ∑ x ∈ U.erase v, ((U.erase v).filter (G.Adj x)).card := by omega
  exact hmin (U.erase v) (Finset.erase_ssubset hv) hs

/-- In the odd threshold `2δ-1`, deleting two adjacent degree-δ vertices costs
    exactly the budget for two vertices. Such a pair is forbidden in a minimal excess set. -/
lemma minimal_odd_excess_no_adjacent_lows (δ : ℕ) (hδ : 0 < δ) (U : Finset V)
    (h : (2*δ-1)*U.card < ∑ v ∈ U, (U.filter (G.Adj v)).card)
    (hmin : ∀ W : Finset V, W ⊂ U →
      ¬ (2*δ-1)*W.card < ∑ v ∈ W, (W.filter (G.Adj v)).card) :
    ∀ x ∈ U, ∀ y ∈ U, G.Adj x y →
      (U.filter (G.Adj x)).card = δ → (U.filter (G.Adj y)).card = δ → False := by
  intro x hx y hy hxy hdx hdy
  have hy' : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hxy.symm.ne, hy⟩
  have hdy' : ((U.erase x).filter (G.Adj y)).card+1 = δ := by
    have hd := degree_erase_add G U hx y
    rw [hdy, if_pos hxy.symm] at hd
    omega
  have hc1 : (U.erase x).card+1 = U.card := by
    rw [Finset.card_erase_of_mem hx]
    have := Finset.card_pos.mpr (show U.Nonempty from ⟨x, hx⟩)
    omega
  have hc2 : ((U.erase x).erase y).card+1 = (U.erase x).card := by
    rw [Finset.card_erase_of_mem hy']
    have := Finset.card_pos.mpr (show (U.erase x).Nonempty from ⟨y, hy'⟩)
    omega
  have hc : ((U.erase x).erase y).card+2 = U.card := by omega
  have hmul : (2*δ-1)*U.card = (2*δ-1)*((U.erase x).erase y).card + 2*(2*δ-1) := by
    rw [← hc]
    ring
  have hm1 := degree_sum_erase_add G U hx
  rw [hdx] at hm1
  have hm2 := degree_sum_erase_add G (U.erase x) hy'
  have hs : (2*δ-1)*((U.erase x).erase y).card <
      ∑ v ∈ (U.erase x).erase y, (((U.erase x).erase y).filter (G.Adj v)).card := by omega
  exact hmin _ ((Finset.erase_ssubset hy').trans (Finset.erase_ssubset hx)) hs

/-- A minimal strict average-degree core, with its precise threshold and minimality retained. -/
lemma exists_minimal_core [Fintype V] (k : ℕ)
    (hd : k*Fintype.card V < 2*Nat.card G.edgeSet) :
    ∃ U : Finset V, U.Nonempty ∧
      k*U.card < (∑ v ∈ U, (U.filter (G.Adj v)).card) ∧
      (∀ W : Finset V, W ⊂ U → ¬ k*W.card < ∑ v ∈ W, (W.filter (G.Adj v)).card) ∧
      ∀ v ∈ U, k/2+1 ≤ (U.filter (G.Adj v)).card := by
  have hin : k*(univ : Finset V).card < ∑ v ∈ (univ : Finset V), (univ.filter (G.Adj v)).card := by
    rw [card_univ, ambient_degree_sum_eq_twice_edges G]
    exact hd
  obtain ⟨U, hu, _, he, hm⟩ := exists_minimal_excess G k univ hin
  exact ⟨U, hu, he, hm, minimal_excess_min_degree G k U he hm⟩

end Graph133.RadiusThreeDensity

namespace Graph133.RadiusThreeDensity

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Deleting a collection of vertices removes all of its incident edges. In the
    doubled-degree sum the internal edges must not be counted twice again. -/
lemma degree_sum_delete_set (U C : Finset V) (hC : C ⊆ U) :
    (∑ v ∈ U, (U.filter (G.Adj v)).card) + (∑ v ∈ C, (C.filter (G.Adj v)).card) =
      (∑ v ∈ U \ C, ((U \ C).filter (G.Adj v)).card) +
        2*(∑ v ∈ C, (U.filter (G.Adj v)).card) := by
  let D := U \ C
  have hU : D ∪ C = U := Finset.sdiff_union_of_subset hC
  have hdis : Disjoint D C := by
    apply Finset.disjoint_left.mpr
    intro x hx hxC
    exact (Finset.mem_sdiff.mp hx).2 hxC
  have hadd : ∀ v : V, (U.filter (G.Adj v)).card =
      (D.filter (G.Adj v)).card + (C.filter (G.Adj v)).card := by
    intro v
    have heq : U.filter (G.Adj v) = (D.filter (G.Adj v)) ∪ (C.filter (G.Adj v)) := by
      rw [← Finset.filter_union, hU]
    have hdf : Disjoint (D.filter (G.Adj v)) (C.filter (G.Adj v)) :=
      hdis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [heq, Finset.card_union_of_disjoint hdf]
  have hcross : (∑ v ∈ D, (C.filter (G.Adj v)).card) =
      ∑ v ∈ C, (D.filter (G.Adj v)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases hadj : G.Adj x y
    · simp [hadj, hadj.symm]
    · have hadj' : ¬G.Adj y x := fun hy => hadj hy.symm
      simp [hadj, hadj']
  have hsplit : (∑ v ∈ U, (U.filter (G.Adj v)).card) =
      (∑ v ∈ D, (U.filter (G.Adj v)).card) + ∑ v ∈ C, (U.filter (G.Adj v)).card := by
    rw [← Finset.sum_union hdis, hU]
  have hD : (∑ v ∈ D, (U.filter (G.Adj v)).card) =
      (∑ v ∈ D, (D.filter (G.Adj v)).card) + ∑ v ∈ D, (C.filter (G.Adj v)).card := by
    simp_rw [hadd]
    rw [Finset.sum_add_distrib]
  have hCs : (∑ v ∈ C, (U.filter (G.Adj v)).card) =
      (∑ v ∈ C, (D.filter (G.Adj v)).card) + ∑ v ∈ C, (C.filter (G.Adj v)).card := by
    simp_rw [hadd]
    rw [Finset.sum_add_distrib]
  change (∑ v ∈ U, (U.filter (G.Adj v)).card) + (∑ v ∈ C, (C.filter (G.Adj v)).card) =
      (∑ v ∈ D, (D.filter (G.Adj v)).card) + 2*(∑ v ∈ C, (U.filter (G.Adj v)).card)
  omega

/-- An inclusion-minimal strict even-threshold degree-excess set cannot contain a
    nonempty induced 2-regular subset all of whose vertices have core degree δ. -/
lemma minimal_even_excess_no_regular_cycle (δ : ℕ) (hδ : 0 < δ) (U C : Finset V)
    (hexcess : 2*(δ-1)*U.card < ∑ v ∈ U, (U.filter (G.Adj v)).card)
    (hminimal : ∀ W : Finset V, W ⊂ U →
      ¬ 2*(δ-1)*W.card < ∑ v ∈ W, (W.filter (G.Adj v)).card)
    (hC : C ⊆ U) (hne : C.Nonempty)
    (hdegU : ∀ v ∈ C, (U.filter (G.Adj v)).card = δ)
    (hdegC : ∀ v ∈ C, (C.filter (G.Adj v)).card = 2) : False := by
  let D := U \ C
  have hU : D ∪ C = U := Finset.sdiff_union_of_subset hC
  have hdis : Disjoint D C := by
    apply Finset.disjoint_left.mpr
    intro x hx hxC
    exact (Finset.mem_sdiff.mp hx).2 hxC
  have hcard : D.card+C.card=U.card := by rw [← Finset.card_union_of_disjoint hdis, hU]
  have hproper : D ⊂ U := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.sdiff_subset, ?_⟩
    intro heq
    have hpos : 0<C.card := Finset.card_pos.mpr hne
    rw [heq] at hcard
    omega
  have hsumU : (∑ v ∈ C, (U.filter (G.Adj v)).card) = δ*C.card := by
    calc
      _ = ∑ _v ∈ C, δ := Finset.sum_congr rfl hdegU
      _ = _ := by simp [Nat.mul_comm]
  have hsumC : (∑ v ∈ C, (C.filter (G.Adj v)).card) = 2*C.card := by
    calc
      _ = ∑ _v ∈ C, 2 := Finset.sum_congr rfl hdegC
      _ = _ := by simp [Nat.mul_comm]
  have hmass := degree_sum_delete_set G U C hC
  rw [hsumU, hsumC] at hmass
  change (∑ v ∈ U, (U.filter (G.Adj v)).card) + 2*C.card =
      (∑ v ∈ D, (D.filter (G.Adj v)).card) + 2*(δ*C.card) at hmass
  have hcharge : 2*(δ-1)*U.card = 2*(δ-1)*D.card + 2*(δ-1)*C.card := by
    rw [← hcard]
    ring
  have hdelta : δ=(δ-1)+1 := by omega
  have hchargeC : 2*(δ*C.card) = 2*(δ-1)*C.card + 2*C.card := by
    calc
      _ = 2*(((δ-1)+1)*C.card) := congrArg (fun d : ℕ => 2*(d*C.card)) hdelta
      _ = _ := by ring
  have hd : 2*(δ-1)*D.card < ∑ v ∈ D, (D.filter (G.Adj v)).card := by omega
  exact hminimal D hproper hd

end Graph133.RadiusThreeDensity

namespace Graph133.Girth

open Finset

/-- Pack mutually separated intervals of positive width into a finite interval. If all
    available cells are used, both extreme positions must be attained by starting points. -/
theorem packing {V : Type*} [DecidableEq V] (B : Finset V) (idx : V → ℕ) (w m : ℕ)
    (hw : 0 < w) (hm : w+2 < m)
    (lo : ∀ x ∈ B, w+2 ≤ idx x) (hi : ∀ x ∈ B, idx x < m)
    (sep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → idx x ≤ idx y → idx x+w ≤ idx y) :
    B.card*w ≤ m-3 ∧ (m-3 ≤ B.card*w →
      (∃ x ∈ B, idx x = w+2) ∧ (∃ x ∈ B, idx x = m-1)) := by
  let P : Finset (V × ℕ) := B ×ˢ range w
  let f : V × ℕ → ℕ := fun z => idx z.1 + z.2
  let I : Finset ℕ := Ico (w+2) (m+w-1)
  have hf : Set.InjOn f (↑P : Set (V × ℕ)) := by
    rintro ⟨x,a⟩ hx ⟨y,b⟩ hy h
    change (x,a) ∈ P at hx
    change (y,b) ∈ P at hy
    obtain ⟨hxB, ha⟩ := Finset.mem_product.mp hx
    obtain ⟨hyB, hb⟩ := Finset.mem_product.mp hy
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    change idx x+a = idx y+b at h
    by_cases e : x = y
    · subst y
      have eab : a = b := by omega
      subst b
      rfl
    · rcases le_total (idx x) (idx y) with hxy | hyx
      · have := sep x hxB y hyB e hxy
        omega
      · have := sep y hyB x hxB (Ne.symm e) hyx
        omega
  have hs : P.image f ⊆ I := by
    intro q hq
    obtain ⟨⟨x,a⟩, hz, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hxB, ha⟩ := Finset.mem_product.mp hz
    have ha' := Finset.mem_range.mp ha
    have hxl := lo x hxB
    have hxh := hi x hxB
    change idx x+a ∈ Ico (w+2) (m+w-1)
    rw [Finset.mem_Ico]
    omega
  have hP : P.card = B.card*w := by simp [P]
  have hI : I.card = m-3 := by
    change (Ico (w+2) (m+w-1)).card = m-3
    rw [Nat.card_Ico]
    omega
  have hC : (P.image f).card = B.card*w := (Finset.card_image_iff.mpr hf).trans hP
  constructor
  · have := Finset.card_le_card hs
    omega
  · intro hbig
    have heq : P.image f = I := Finset.eq_of_subset_of_card_le hs (by omega)
    have hfirst : w+2 ∈ I := by
      change w+2 ∈ Ico (w+2) (m+w-1)
      rw [Finset.mem_Ico]
      omega
    have hlast : m+w-2 ∈ I := by
      change m+w-2 ∈ Ico (w+2) (m+w-1)
      rw [Finset.mem_Ico]
      omega
    rw [← heq] at hfirst hlast
    obtain ⟨⟨x,a⟩, hx, hxa⟩ := Finset.mem_image.mp hfirst
    obtain ⟨⟨y,b⟩, hy, hyb⟩ := Finset.mem_image.mp hlast
    obtain ⟨hxB, _⟩ := Finset.mem_product.mp hx
    obtain ⟨hyB, hb⟩ := Finset.mem_product.mp hy
    have hxl := lo x hxB
    have hyh := hi y hyB
    have hb' := Finset.mem_range.mp hb
    change idx x+a = w+2 at hxa
    change idx y+b = m+w-2 at hyb
    exact ⟨⟨x, hxB, by omega⟩, ⟨y, hyB, by omega⟩⟩

end Graph133.Girth

namespace Graph133.Girth

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

/-- The listed vertices and closing edge give an ordinary simple cycle. -/
theorem egirth_le_cyclic_order (G : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n) (f : ℕ → V)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j)
    (step : ∀ i, i+1 < n → G.Adj (f i) (f (i+1)))
    (close : G.Adj (f (n-1)) (f 0)) : G.egirth ≤ (n : ℕ∞) := by
  have edge (i j : Fin n) (h : (i-j).val = 1) : G.Adj (f i.val) (f j.val) := by
    by_cases hji : j ≤ i
    · rw [Fin.sub_val_of_le hji] at h
      have e : i.val = j.val+1 := by have : j.val ≤ i.val := hji; omega
      rw [e]
      exact (step j.val (e ▸ i.isLt)).symm
    · have hj := j.isLt
      have hi := i.isLt
      have hlt : i.val < j.val := lt_of_not_ge hji
      rw [Fin.val_sub, Nat.mod_eq_of_lt (show n-j.val+i.val < n by omega)] at h
      have hi0 : i.val = 0 := by omega
      have hjlast : j.val = n-1 := by omega
      rw [hi0,hjlast]
      exact close.symm
  let hom : cycleGraph n →g G := {
    toFun := fun i => f i.val
    map_rel' := by
      intro i j h
      rcases cycleGraph_adj'.mp h with h | h
      · exact edge i j h
      · exact (edge j i h).symm }
  have mono : Function.Injective hom := by
    intro i j h
    exact Fin.ext (inj i.val j.val i.isLt j.isLt h)
  obtain ⟨v,w,hw,hlen⟩ := (cycleGraph_isContained_iff (show 2 < n by omega)).mp ⟨hom.toCopy mono⟩
  simpa only [hlen] using egirth_le_length hw

theorem inj_prepend {m : ℕ} {f : ℕ → V} {x : V}
    (inj : ∀ i j, i < m → j < m → f i = f j → i=j)
    (fresh : ∀ i < m, x ≠ f i) :
    ∀ i j, i < m+1 → j < m+1 → Nat.casesOn (motive:=fun _ => V) i x f = Nat.casesOn (motive:=fun _ => V) j x f → i=j := by
  rintro (_|i) (_|j) hi hj h
  · rfl
  · exact False.elim (fresh j (by omega) h)
  · exact False.elim (fresh i (by omega) h.symm)
  · exact congrArg Nat.succ (inj i j (by omega) (by omega) h)

theorem step_prepend {m : ℕ} {f : ℕ → V} {x : V} (hx : G.Adj x (f 0))
    (step : ∀ i, i+1 < m → G.Adj (f i) (f (i+1))) :
    ∀ i, i+1 < m+1 → G.Adj (Nat.casesOn i x f) (Nat.casesOn (i+1) x f) := by
  rintro (_|i) hi
  · exact hx
  · exact step i (by omega)

theorem fresh_prepend {m : ℕ} {f : ℕ → V} {z x : V} (ne : z ≠ x)
    (fresh : ∀ i < m, z ≠ f i) : ∀ i < m+1, z ≠ Nat.casesOn i x f := by
  rintro (_|i) hi
  · exact ne
  · exact fresh i (by omega)

theorem attachment_depth {m j : ℕ} {f : ℕ → V} {x : V} (hj : 0 < j) (hjm : j < m)
    (inj : ∀ i l, i < m → l < m → f i = f l → i=l)
    (step : ∀ i, i+1 < m → G.Adj (f i) (f (i+1)))
    (fresh : ∀ i < m, x ≠ f i) (h0 : G.Adj x (f 0)) (hcontact : G.Adj x (f j)) :
    G.egirth ≤ ((j+2 : ℕ) : ℕ∞) := by
  apply egirth_le_cyclic_order G (by omega) (fun i => Nat.casesOn i x f)
  · exact inj_prepend (m:=j+1) (fun i l hi hl => inj i l (by omega) (by omega))
      (fun i hi => fresh i (by omega))
  · exact step_prepend h0 (fun i hi => step i (by omega))
  · simpa using hcontact.symm

/-- Two distinct neighbors returning to the path at j and l produce a cycle
of length l-j+4 using their common endpoint. -/
theorem attachment_separation {m j l : ℕ} {f : ℕ → V} {x y : V} (hj : 0 < j)
    (hjl : j ≤ l) (hlm : l < m) (hne : x ≠ y)
    (inj : ∀ i k, i < m → k < m → f i = f k → i=k)
    (step : ∀ i, i+1 < m → G.Adj (f i) (f (i+1)))
    (fx : ∀ i < m, x ≠ f i) (fy : ∀ i < m, y ≠ f i)
    (hx0 : G.Adj x (f 0)) (hy0 : G.Adj y (f 0))
    (hxj : G.Adj x (f j)) (hyl : G.Adj y (f l)) :
    G.egirth ≤ ((l-j+4 : ℕ) : ℕ∞) := by
  let k := l-j
  let s := fun i => f (j+i)
  have last : j+k=l := by dsimp [k]; omega
  have si : ∀ i a, i < k+1 → a < k+1 → s i = s a → i=a := by
    intro i a hi ha h
    have := inj (j+i) (j+a) (by omega) (by omega) h
    omega
  have ss : ∀ i, i+1 < k+1 → G.Adj (s i) (s (i+1)) := by
    intro i hi
    exact step (j+i) (by omega)
  have xf : ∀ i < k+1, x ≠ s i := fun i hi => fx _ (by omega)
  have yf : ∀ i < k+1, y ≠ s i := fun i hi => fy _ (by omega)
  have ofr : ∀ i < k+1, f 0 ≠ s i := by
    intro i hi h
    have := inj 0 (j+i) (by omega) (by omega) h
    omega
  let a : ℕ → V := fun i => Nat.casesOn i x s
  let b : ℕ → V := fun i => Nat.casesOn i (f 0) a
  let c : ℕ → V := fun i => Nat.casesOn i y b
  apply egirth_le_cyclic_order G (by omega) c
  · exact inj_prepend (inj_prepend (inj_prepend si xf) (fresh_prepend hx0.ne.symm ofr))
      (fresh_prepend hy0.ne (fresh_prepend hne.symm yf))
  · exact step_prepend hy0 (step_prepend hx0.symm (step_prepend (by simpa [s] using hxj) ss))
  · change G.Adj (s k) y
    rw [show s k=f l from congrArg f last]
    exact hyl.symm


end Graph133.Girth

namespace Graph133.Girth

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

theorem blocked_budget [DecidableEq V] (B : Finset V) (w m : ℕ) (hw : 0 < w)
    (hg : ((w+4 : ℕ) : ℕ∞) ≤ G.egirth) (f : ℕ → V)
    (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (step : ∀ i, i+1 < m → G.Adj (f i) (f (i+1))) (hB : B.Nonempty)
    (fresh : ∀ x ∈ B, ∀ i < m, x ≠ f i) (neighbor : ∀ x ∈ B, G.Adj x (f 0))
    (blocked : ∀ x ∈ B, ∃ i, 0 < i ∧ i < m ∧ G.Adj x (f i)) :
    w+2 < m ∧ B.card*w ≤ m-3 ∧ (m-3 ≤ B.card*w →
      (∃ x ∈ B, G.Adj x (f (w+2))) ∧
      (∃ x ∈ B, ∀ i, 0 < i → i < m → (G.Adj x (f i) ↔ i = m-1))) := by
  classical
  have first (x : V) (hx : x ∈ B) (i : ℕ) (hp : 0 < i) (hi : i < m) (e : G.Adj x (f i)) :
      w+2 ≤ i := by
    have bound := hg.trans (attachment_depth hp hi inj step (fresh x hx) (neighbor x hx) e)
    have n : w+4 ≤ i+2 := by exact_mod_cast bound
    omega
  have apart {x y : V} (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) {i j : ℕ} (hip : 0 < i)
      (hij : i ≤ j) (hjm : j < m) (ex : G.Adj x (f i)) (ey : G.Adj y (f j)) : i+w ≤ j := by
    have bound := hg.trans (attachment_separation hip hij hjm hne inj step
      (fresh x hx) (fresh y hy) (neighbor x hx) (neighbor y hy) ex ey)
    have n : w+4 ≤ j-i+4 := by exact_mod_cast bound
    omega
  obtain ⟨b,hb⟩ := hB
  obtain ⟨i,hip,him,ei⟩ := blocked b hb
  have hm : w+2 < m := lt_of_le_of_lt (first b hb i hip him ei) him
  have packed (a : V → ℕ) (spec : ∀ x ∈ B, 0 < a x ∧ a x < m ∧ G.Adj x (f (a x))) :=
    packing B a w m hw hm (fun x hx => first x hx _ (spec x hx).1 (spec x hx).2.1 (spec x hx).2.2)
      (fun x hx => (spec x hx).2.1)
      (fun x hx y hy ne le => apart hx hy ne (spec x hx).1 le (spec y hy).2.1
        (spec x hx).2.2 (spec y hy).2.2)
  let a := fun x => if hx : x ∈ B then (blocked x hx).choose else 0
  have spec (x : V) (hx : x ∈ B) : 0 < a x ∧ a x < m ∧ G.Adj x (f (a x)) := by
    simpa only [a,dif_pos hx] using (blocked x hx).choose_spec
  have cap := packed a spec
  refine ⟨hm,cap.1,?_⟩
  intro eq
  obtain ⟨⟨u,hu,hfirst⟩,⟨z,hz,hlast⟩⟩ := cap.2 eq
  have ez : G.Adj z (f (m-1)) := hlast ▸ (spec z hz).2.2
  refine ⟨⟨u,hu,hfirst ▸ (spec u hu).2.2⟩, z,hz,?_⟩
  intro j hj hjm
  refine ⟨?_,fun e => e ▸ ez⟩
  intro contact
  let a' := fun x => if x = z then j else a x
  have spec' (x : V) (hx : x ∈ B) : 0 < a' x ∧ a' x < m ∧ G.Adj x (f (a' x)) := by
    by_cases he : x = z
    · subst x
      simpa [a'] using And.intro hj (And.intro hjm contact)
    · simpa only [a',if_neg he] using spec x hx
  obtain ⟨y,hy,end'⟩ := ((packed a' spec').2 eq).2
  by_cases hyz : y = z
  · simpa [a',hyz] using end'
  · have eqy : a y = m-1 := by simpa [a',hyz] using end'
    have ey : G.Adj y (f (m-1)) := eqy ▸ (spec y hy).2.2
    have := apart hy hz hyz (i:=m-1) (j:=m-1) (by omega) (by omega) (by omega) ey ez
    omega

theorem endpoint_options [DecidableEq V] [DecidableRel G.Adj] (A : Finset V) (w m d : ℕ)
    (hw : 0 < w) (hm : 2 ≤ m) (hd : 2 ≤ d) (hg : ((w+4 : ℕ) : ℕ∞) ≤ G.egirth) (f : ℕ → V)
    (mem : ∀ i < m, f i ∈ A) (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (adj : ∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))
    (degree : d ≤ (A.filter (G.Adj (f 0))).card) :
    (∃ x ∈ A, G.Adj x (f 0) ∧ (∀ i < m, x ≠ f i) ∧
      ∀ i, 0 < i → i < m → ¬G.Adj x (f i)) ∨
    (w*(d-1)+3 ≤ m ∧ (m ≤ w*(d-1)+3 →
      (∃ x ∈ A, (∀ i < m,x ≠ f i) ∧ G.Adj x (f 0) ∧ G.Adj x (f (w+2))) ∧
      (∃ x ∈ A, (∀ i < m,x ≠ f i) ∧ ∀ i < m, G.Adj x (f i) ↔ i = 0 ∨ i+1 = m))) := by
  classical
  let N := A.filter (G.Adj (f 0))
  let B := N.erase (f 1)
  have h01 : G.Adj (f 0) (f 1) := (adj 0 1 (by omega) (by omega)).mpr (by omega)
  have h1 : f 1 ∈ N := mem_filter.mpr ⟨mem 1 (by omega),h01⟩
  have nc : B.card+1 = N.card := card_erase_add_one h1
  have dN : d ≤ N.card := degree
  have dB : d-1 ≤ B.card := by omega
  have pos : B.Nonempty := card_pos.mp (by omega)
  have inA (x : V) (hx : x ∈ B) : x ∈ A := (mem_filter.mp (mem_erase.mp hx).2).1
  have near (x : V) (hx : x ∈ B) : G.Adj x (f 0) := (mem_filter.mp (mem_erase.mp hx).2).2.symm
  have fresh (x : V) (hx : x ∈ B) (i : ℕ) (hi : i < m) : x ≠ f i := by
    intro eq
    have e := (adj 0 i (by omega) hi).mp (eq ▸ (near x hx).symm)
    have hi1 : i = 1 := by omega
    exact (mem_erase.mp hx).1 (hi1 ▸ eq)
  have step (i : ℕ) (hi : i+1 < m) : G.Adj (f i) (f (i+1)) :=
    (adj i (i+1) (by omega) hi).mpr (by omega)
  by_cases hb : ∀ x ∈ B, ∃ i, 0 < i ∧ i < m ∧ G.Adj x (f i)
  · right
    obtain ⟨hm',cap,extreme⟩ := blocked_budget B w m hw hg f inj step pos fresh near hb
    have mul : w*(d-1) ≤ B.card*w := by simpa only [Nat.mul_comm w] using Nat.mul_le_mul_right w dB
    refine ⟨by omega,?_⟩
    intro tight
    obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := extreme (by omega)
    refine ⟨⟨x,inA x hx,fresh x hx,near x hx,ex⟩,y,inA y hy,fresh y hy,?_⟩
    intro i hi
    by_cases h0 : i = 0
    · subst i
      simp [near y hy]
    · rw [ey i (by omega) hi]
      omega
  · push Not at hb
    obtain ⟨x,hx,h⟩ := hb
    exact Or.inl ⟨x,inA x hx,near x hx,fresh x hx,h⟩


end Graph133.Girth

namespace Graph133.GirthEquality

open SimpleGraph Finset

/-- An induced p-vertex path and an outside vertex attached precisely to its
two endpoints determine an induced cycle on p+1 vertices in the same set. -/
theorem close_path_to_cycle {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (p : ℕ) (hp : 2 ≤ p) (f : ℕ → V) (w : V)
    (hmem : ∀ i < p, f i ∈ A)
    (hinj : ∀ i j, i < p → j < p → f i = f j → i = j)
    (hadj : ∀ i j, i < p → j < p →
      (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))
    (hwA : w ∈ A) (hwfresh : ∀ i < p, w ≠ f i)
    (hw : ∀ i < p, G.Adj w (f i) ↔ i = 0 ∨ i+1 = p) :
    ∃ c : ℕ → V, (∀ i < p+1, c i ∈ A) ∧
      (∀ i j, i < p+1 → j < p+1 → c i = c j → i = j) ∧
      (∀ i j, i < p+1 → j < p+1 →
        (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
          (i = 0 ∧ j+1 = p+1) ∨ (j = 0 ∧ i+1 = p+1))) := by
  classical
  let c (i : ℕ) : V := if i < p then f i else w
  have hC (i : ℕ) (hi : i < p) : c i = f i := by simp [c,hi]
  have hcp : c p = w := by simp [c]
  refine ⟨c,?_,?_,?_⟩
  · intro i hi
    by_cases h : i < p
    · rw [hC i h]
      exact hmem i h
    · have e : i = p := by omega
      rw [e,hcp]
      exact hwA
  · intro i j hi hj e
    by_cases hi' : i < p <;> by_cases hj' : j < p
    · rw [hC i hi',hC j hj'] at e
      exact hinj i j hi' hj' e
    · have hjp : j = p := by omega
      rw [hC i hi',hjp,hcp] at e
      exact (hwfresh i hi' e.symm).elim
    · have hip : i = p := by omega
      rw [hip,hcp,hC j hj'] at e
      exact (hwfresh j hj' e).elim
    · omega
  · intro i j hi hj
    by_cases hi' : i < p <;> by_cases hj' : j < p
    · rw [hC i hi',hC j hj',hadj i j hi' hj']
      omega
    · have hjp : j = p := by omega
      subst j
      rw [hC i hi',hcp,G.adj_comm,hw i hi']
      omega
    · have hip : i = p := by omega
      subst i
      rw [hcp,hC j hj',hw j hj']
      omega
    · have hip : i = p := by omega
      have hjp : j = p := by omega
      subst i
      subst j
      rw [hcp]
      simp
      omega

end Graph133.GirthEquality

namespace Graph133.GirthEquality

open SimpleGraph Finset

/-- In a large cyclic order, two outside attachments of the same span at adjacent
start vertices give a simple cycle of length six. The two witnesses are
distinct in a triangle-free graph. Only the neighboring cycle edges and its
injectivity are used here. -/
theorem shifted_attachments_six_at {V : Type*} (G : SimpleGraph V)
    (m offset : ℕ) (hOff : 3 ≤ offset) (hm : offset+4 ≤ m) (c : ℕ → V)
    (hinj : ∀ i j, i < m → j < m → c i = c j → i = j)
    (h01 : G.Adj (c 0) (c 1)) (h67 : G.Adj (c offset) (c (offset+1)))
    (htriangle : ∀ a b d : V, G.Adj a b → G.Adj b d → G.Adj d a → False)
    (w₀ w₁ : V)
    (ho₀ : ∀ i < m, w₀ ≠ c i) (ho₁ : ∀ i < m, w₁ ≠ c i)
    (ha₀ : G.Adj w₀ (c 0)) (hb₀ : G.Adj w₀ (c offset))
    (ha₁ : G.Adj w₁ (c 1)) (hb₁ : G.Adj w₁ (c (offset+1))) :
    ∃ f : ℕ → V, (∀ i j, i < 6 → j < 6 → f i = f j → i = j) ∧
      (∀ i, i+1 < 6 → G.Adj (f i) (f (i+1))) ∧ G.Adj (f 5) (f 0) := by
  classical
  have hne (i j : ℕ) (hi : i < m) (hj : j < m) (h : i ≠ j) : c i ≠ c j :=
    fun e => h (hinj i j hi hj e)
  have hne01 := hne 0 1 (by omega) (by omega) (by omega)
  have hne06 := hne 0 offset (by omega) (by omega) (by omega)
  have hne07 := hne 0 (offset+1) (by omega) (by omega) (by omega)
  have hne16 := hne 1 offset (by omega) (by omega) (by omega)
  have hne17 := hne 1 (offset+1) (by omega) (by omega) (by omega)
  have hne67 := hne offset (offset+1) (by omega) (by omega) (by omega)
  have hww : w₀ ≠ w₁ := by
    intro eq
    exact htriangle (c 0) (c 1) w₁ h01 ha₁.symm (eq ▸ ha₀)
  have h00 := ho₀ 0 (by omega)
  have h01w := ho₀ 1 (by omega)
  have h06 := ho₀ offset (by omega)
  have h07 := ho₀ (offset+1) (by omega)
  have h10 := ho₁ 0 (by omega)
  have h11 := ho₁ 1 (by omega)
  have h16 := ho₁ offset (by omega)
  have h17 := ho₁ (offset+1) (by omega)
  let f (i : ℕ) : V :=
    if i = 0 then c 0 else if i = 1 then c 1 else if i = 2 then w₁
    else if i = 3 then c (offset+1) else if i = 4 then c offset else w₀
  refine ⟨f,?_,?_,?_⟩
  · intro i j hi hj e
    interval_cases i <;> interval_cases j <;> simp [f] at e
    all_goals first
      | rfl
      | exact (hne01 e).elim
      | exact (hne01 e.symm).elim
      | exact (hne06 e).elim
      | exact (hne06 e.symm).elim
      | exact (hne07 e).elim
      | exact (hne07 e.symm).elim
      | exact (hne16 e).elim
      | exact (hne16 e.symm).elim
      | exact (hne17 e).elim
      | exact (hne17 e.symm).elim
      | exact (hne67 e).elim
      | exact (hne67 e.symm).elim
      | exact (hww e).elim
      | exact (hww e.symm).elim
      | exact (h00 e).elim
      | exact (h00 e.symm).elim
      | exact (h01w e).elim
      | exact (h01w e.symm).elim
      | exact (h06 e).elim
      | exact (h06 e.symm).elim
      | exact (h07 e).elim
      | exact (h07 e.symm).elim
      | exact (h10 e).elim
      | exact (h10 e.symm).elim
      | exact (h11 e).elim
      | exact (h11 e.symm).elim
      | exact (h16 e).elim
      | exact (h16 e.symm).elim
      | exact (h17 e).elim
      | exact (h17 e.symm).elim
  · intro i hi
    have hi' : i < 5 := by omega
    interval_cases i
    · simpa [f] using h01
    · simpa [f] using ha₁.symm
    · simpa [f] using hb₁
    · simpa [f] using h67.symm
    · simpa [f] using hb₀.symm
  · simpa [f] using ha₀

/-- A blocker at a specified offset on each longest path yields a six-cycle when
there is an induced cycle one vertex longer than those paths. Take the
two paths obtained by deleting respectively the predecessor of vertex
zero and the predecessor of vertex one. -/
theorem rotated_cycle_six_at {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (m offset : ℕ) (hOff : 3 ≤ offset) (hm : offset+4 ≤ m) (c : ℕ → V)
    (hmem : ∀ i < m, c i ∈ A)
    (hinj : ∀ i j, i < m → j < m → c i = c j → i = j)
    (hadj : ∀ i j, i < m → j < m →
      (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
        (i = 0 ∧ j+1 = m) ∨ (j = 0 ∧ i+1 = m)))
    (htriangle : ∀ a b d : V, G.Adj a b → G.Adj b d → G.Adj d a → False)
    (hattach : ∀ f : ℕ → V, (∀ i < m-1, f i ∈ A) →
      (∀ i j, i < m-1 → j < m-1 → f i = f j → i = j) →
      (∀ i j, i < m-1 → j < m-1 →
        (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) →
      ∃ w ∈ A, (∀ i < m-1, w ≠ f i) ∧ G.Adj w (f 0) ∧ G.Adj w (f offset)) :
    ∃ f : ℕ → V, (∀ i j, i < 6 → j < 6 → f i = f j → i = j) ∧
      (∀ i, i+1 < 6 → G.Adj (f i) (f (i+1))) ∧ G.Adj (f 5) (f 0) := by
  have hm0 (i : ℕ) (hi : i < m-1) : c i ∈ A :=
    hmem i (by omega)
  have hi0 (i j : ℕ) (hi : i < m-1) (hj : j < m-1) (e : c i = c j) : i = j :=
    hinj i j (by omega) (by omega) e
  have ha0 (i j : ℕ) (hi : i < m-1) (hj : j < m-1) :
      G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i := by
    rw [hadj i j (by omega) (by omega)]
    omega
  let f₁ (i : ℕ) : V := c (i+1)
  have hm1 (i : ℕ) (hi : i < m-1) : f₁ i ∈ A :=
    hmem (i+1) (by omega)
  have hi1 (i j : ℕ) (hi : i < m-1) (hj : j < m-1) (e : f₁ i = f₁ j) : i = j := by
    have h := hinj (i+1) (j+1) (by omega) (by omega) e
    omega
  have ha1 (i j : ℕ) (hi : i < m-1) (hj : j < m-1) :
      G.Adj (f₁ i) (f₁ j) ↔ i+1 = j ∨ j+1 = i := by
    change G.Adj (c (i+1)) (c (j+1)) ↔ _
    rw [hadj _ _ (by omega) (by omega)]
    omega
  obtain ⟨w₀,_,hf₀,hw₀0,hw₀6⟩ := hattach c hm0 hi0 ha0
  obtain ⟨w₁,_,hf₁,hw₁0,hw₁6⟩ := hattach f₁ hm1 hi1 ha1
  have hw₁1 : G.Adj w₁ (c 1) := hw₁0
  have hw₁7 : G.Adj w₁ (c (offset+1)) := hw₁6
  have hout₀ (i : ℕ) (hi : i < m) : w₀ ≠ c i := by
    by_cases h : i < m-1
    · exact hf₀ i h
    · intro eq
      have e : i = m-1 := by omega
      rw [eq,e] at hw₀6
      have bad := (hadj (m-1) offset (by omega) (by omega)).mp hw₀6
      omega
  have hout₁ (i : ℕ) (hi : i < m) : w₁ ≠ c i := by
    by_cases h : i = 0
    · intro eq
      rw [eq,h] at hw₁7
      have bad := (hadj 0 (offset+1) (by omega) (by omega)).mp hw₁7
      omega
    · have he : i-1+1 = i := by omega
      have hf : w₁ ≠ f₁ (i-1) := hf₁ (i-1) (by omega)
      change w₁ ≠ c (i-1+1) at hf
      simpa only [he] using hf
  have h01 : G.Adj (c 0) (c 1) := (hadj 0 1 (by omega) (by omega)).mpr (by omega)
  have h67 : G.Adj (c offset) (c (offset+1)) := (hadj offset (offset+1) (by omega) (by omega)).mpr (by omega)
  exact shifted_attachments_six_at G m offset hOff hm c hinj h01 h67 htriangle w₀ w₁
    hout₀ hout₁ hw₀0 hw₀6 hw₁1 hw₁7


end Graph133.GirthEquality

namespace Graph133.Girth

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V}

theorem extend_order_with_tail {A : Finset V} {m : ℕ} {f : ℕ → V} {x : V}
    (mem : ∀ i < m, f i ∈ A) (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (adj : ∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))
    (hx : x ∈ A) (h0 : G.Adj x (f 0)) (fresh : ∀ i < m,x ≠ f i)
    (clear : ∀ i, 0 < i → i < m → ¬G.Adj x (f i)) :
    ∃ q : ℕ → V, (∀ i < m+1,q i ∈ A) ∧ (∀ i j, i < m+1 → j < m+1 → q i = q j → i = j) ∧
      (∀ i j, i < m+1 → j < m+1 → (G.Adj (q i) (q j) ↔ i+1 = j ∨ j+1 = i)) ∧
      (∀ i, q (i+1) = f i) := by
  refine ⟨fun i => Nat.casesOn i x f,?_,inj_prepend inj fresh,?_,fun _ => rfl⟩
  · rintro (_|i) hi
    · exact hx
    · exact mem i (by omega)
  · rintro (_|i) (_|j) hi hj
    · simp
    · change G.Adj x (f j) ↔ _
      by_cases z : j = 0
      · simp [z,h0]
      · simp [z,clear j (by omega) (by omega)]
    · change G.Adj (f i) x ↔ _
      by_cases z : i = 0
      · simp [z,h0.symm]
      · have hn : ¬G.Adj (f i) x := fun h => clear i (by omega) (by omega) h.symm
        simp [z,hn]
    · change G.Adj (f i) (f j) ↔ _
      rw [adj i j (by omega) (by omega)]
      omega

theorem extend_order {A : Finset V} {m : ℕ} {f : ℕ → V} {x : V}
    (mem : ∀ i < m, f i ∈ A) (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (adj : ∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))
    (hx : x ∈ A) (h0 : G.Adj x (f 0)) (fresh : ∀ i < m,x ≠ f i)
    (clear : ∀ i, 0 < i → i < m → ¬G.Adj x (f i)) :
    ∃ q : ℕ → V, (∀ i < m+1,q i ∈ A) ∧ (∀ i j, i < m+1 → j < m+1 → q i = q j → i = j) ∧
      (∀ i j, i < m+1 → j < m+1 → (G.Adj (q i) (q j) ↔ i+1 = j ∨ j+1 = i)) := by
  obtain ⟨q, qm, qi, qa, _⟩ := extend_order_with_tail mem inj adj hx h0 fresh clear
  exact ⟨q, qm, qi, qa⟩

theorem grow_to_bound [DecidableEq V] [DecidableRel G.Adj]
    (A : Finset V) (w d : ℕ) (hw : 0 < w) (hd : 2 ≤ d)
    (hg : ((w+4 : ℕ) : ℕ∞) ≤ G.egirth) (nonempty : A.Nonempty)
    (degree : ∀ v ∈ A, d ≤ (A.filter (G.Adj v)).card) :
    ∃ f : ℕ → V, (∀ i < w*(d-1)+3,f i ∈ A) ∧
      (∀ i j, i < w*(d-1)+3 → j < w*(d-1)+3 → f i = f j → i = j) ∧
      (∀ i j, i < w*(d-1)+3 → j < w*(d-1)+3 → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) := by
  classical
  have grow (n : ℕ) (hn : n+1 ≤ w*(d-1)+3) : ∃ f : ℕ → V, (∀ i < n+1,f i ∈ A) ∧
      (∀ i j, i < n+1 → j < n+1 → f i = f j → i = j) ∧
      (∀ i j, i < n+1 → j < n+1 → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) := by
    induction n with
    | zero =>
      obtain ⟨u,hu⟩ := nonempty
      refine ⟨fun _ => u,fun _ _ => hu, fun i j hi hj _ => by omega,?_⟩
      intro i j hi hj
      constructor
      · intro e; exact False.elim (G.irrefl e)
      · omega
    | succ n ih =>
      obtain ⟨f,mem,inj,adj⟩ := ih (by omega)
      have hd0 := degree _ (mem 0 (by omega))
      have free : ∃ x ∈ A, G.Adj x (f 0) ∧ (∀ i < n+1,x ≠ f i) ∧
          ∀ i, 0 < i → i < n+1 → ¬G.Adj x (f i) := by
        by_cases z : n = 0
        · subst n
          obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A.filter (G.Adj (f 0))).card by omega)
          obtain ⟨hA,he⟩ := mem_filter.mp hx
          refine ⟨x,hA,he.symm,?_,fun i hi him => by omega⟩
          intro i hi
          have h : i = 0 := by omega
          simpa [h] using he.ne.symm
        · rcases endpoint_options A w (n+1) d hw (by omega) hd hg f mem inj adj hd0 with hf | hs
          · exact hf
          · omega
      obtain ⟨x,hx,near,fr,cl⟩ := free
      exact extend_order mem inj adj hx near fr cl
  exact grow (w*(d-1)+2) (by omega)

end Graph133.Girth

namespace Graph133.Girth

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V}

theorem triangle_egirth_le_three {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hca : G.Adj c a) : G.egirth ≤ (3 : ℕ∞) := by
  let q (i : ℕ) := if i = 0 then a else if i = 1 then b else c
  have ab := hab.ne
  have bc := hbc.ne
  have ca := hca.ne
  apply egirth_le_cyclic_order G (n:=3) (by decide) q
  · intro i j hi hj he
    interval_cases i <;> interval_cases j <;> simp_all [q]
  · intro i hi
    have : i ≤ 1 := by omega
    interval_cases i <;> simp_all [q]
  · simpa [q] using hca

/-- In girth at least w+4, w≥3, minimum degree d≥3 in an induced subgraph
forces an induced path on strictly more than the elementary packing bound. -/
theorem strict_min_degree [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj]
    (A : Finset V) (w d : ℕ) (hw : 3 ≤ w) (hd : 3 ≤ d)
    (hg : ((w+4 : ℕ) : ℕ∞) ≤ G.egirth) (hne : A.Nonempty)
    (degree : ∀ v ∈ A, d ≤ (A.filter (G.Adj v)).card) : w*(d-1)+4 ≤ G.path := by
  classical
  let p := G.path
  by_contra! bad
  obtain ⟨f,mem,inj,adj⟩ := grow_to_bound A w d (by omega) (by omega) hg hne degree
  have lower := OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1.le_path_of_fun
    G f (w*(d-1)+3) inj adj
  have eq : w*(d-1)+3 = p := by dsimp [p]; omega
  rw [eq] at mem inj adj
  have size := Nat.mul_le_mul_left w (show 2 ≤ d-1 by omega)
  have h7 : 7 ≤ G.egirth := by
    refine le_trans ?_ hg
    exact_mod_cast (show 7 ≤ w+4 by omega)
  have extreme (t : ℕ → V) (tm : ∀ i < p, t i ∈ A)
      (ti : ∀ i j, i < p → j < p → t i = t j → i = j)
      (ta : ∀ i j, i < p → j < p → (G.Adj (t i) (t j) ↔ i+1 = j ∨ j+1 = i)) :
      (∃ x ∈ A, (∀ i < p,x ≠ t i) ∧ G.Adj x (t 0) ∧ G.Adj x (t (w+2))) ∧
      (∃ x ∈ A, (∀ i < p,x ≠ t i) ∧ ∀ i < p, G.Adj x (t i) ↔ i = 0 ∨ i+1 = p) := by
    rcases endpoint_options A w p d (by omega) (by omega) (by omega) hg t tm ti ta
      (degree _ (tm 0 (by omega))) with free | sat
    · obtain ⟨x,hx,h0,fr,cl⟩ := free
      obtain ⟨q,_,qi,qa⟩ := extend_order tm ti ta hx h0 fr cl
      have lower' := OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1.le_path_of_fun
        G q (p+1) qi qa
      change p+1 ≤ p at lower'
      omega
    · exact sat.2 (by omega)
  obtain ⟨x,hx,fr,ends⟩ := (extreme f mem inj adj).2
  obtain ⟨c,cm,ci,ca⟩ := Graph133.GirthEquality.close_path_to_cycle G A p (by omega) f x mem inj adj hx fr ends
  obtain ⟨q,qi,qs,qc⟩ := Graph133.GirthEquality.rotated_cycle_six_at G A (p+1) (w+2) (by omega)
    (by omega) c cm ci ca (fun _ _ _ h1 h2 h3 => by
      have imp := h7.trans (triangle_egirth_le_three h1 h2 h3)
      norm_num at imp)
    (fun t tm ti ta => (extreme t (by simpa using tm) (by simpa using ti) (by simpa using ta)).1)
  have small := egirth_le_cyclic_order G (n:=6) (by decide) q qi qs qc
  have imp := h7.trans small
  norm_num at imp

theorem girth_seven_density_bound [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj]
    (r : ℕ) (gap : r+4 ≤ G.path) (dense : (G.path-r)*Fintype.card V < 2*Nat.card G.edgeSet)
    (h7 : 7 ≤ G.egirth) : 3*((G.path-r)/2)+4 ≤ G.path := by
  obtain ⟨U,ne,_,_,degree⟩ := Graph133.RadiusThreeDensity.exists_minimal_core G (G.path-r) dense
  have h := strict_min_degree U 3 ((G.path-r)/2+1) (by decide) (by omega) (by simpa using h7) ne degree
  omega


end Graph133.Girth

namespace Graph133.Girth

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V}

theorem longest_in_core [Fintype V] [DecidableEq V] [Nontrivial V]
    (A : Finset V) (n : ℕ) (seed : ∃ g : ℕ → V, (∀ i < n, g i ∈ A) ∧
      (∀ i j, i < n → j < n → g i = g j → i = j) ∧
      (∀ i j, i < n → j < n → (G.Adj (g i) (g j) ↔ i+1 = j ∨ j+1 = i))) :
    ∃ m, n ≤ m ∧ m ≤ G.path ∧ (∃ f : ℕ → V, (∀ i < m, f i ∈ A) ∧
      (∀ i j, i < m → j < m → f i = f j → i = j) ∧
      (∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))) ∧
      ∀ (s : ℕ) (f : ℕ → V), (∀ i < s, f i ∈ A) →
      (∀ i j, i < s → j < s → f i = f j → i = j) →
      (∀ i j, i < s → j < s → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) → s ≤ m := by
  classical
  let P := fun s => ∃ f : ℕ → V, (∀ i < s, f i ∈ A) ∧
    (∀ i j, i < s → j < s → f i = f j → i = j) ∧
    (∀ i j, i < s → j < s → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))
  have le (s : ℕ) (hs : P s) : s ≤ G.path := by
    obtain ⟨f,_,fi,fa⟩ := hs
    exact OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1.le_path_of_fun G f s fi fa
  let m := Nat.findGreatest P G.path
  have witness : P m := Nat.findGreatest_spec (P := P) (le n seed) seed
  refine ⟨m,Nat.le_findGreatest (P := P) (le n seed) seed,Nat.findGreatest_le _,witness,?_⟩
  intro s f fm fi fa
  have hs : P s := ⟨f,fm,fi,fa⟩
  exact Nat.le_findGreatest (le s hs) hs

theorem long_induced_cycle_six [DecidableEq V] [DecidableRel G.Adj]
    (A : Finset V) (m d : ℕ) (hd : 3 ≤ d) (hm : 2 ≤ m) (hg : 6 ≤ G.egirth)
    (f : ℕ → V) (mem : ∀ i < m, f i ∈ A) (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (adj : ∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))
    (degree : d ≤ (A.filter (G.Adj (f 0))).card)
    (maximal : ∀ (s : ℕ) (t : ℕ → V), (∀ i < s, t i ∈ A) →
      (∀ i j, i < s → j < s → t i = t j → i = j) →
      (∀ i j, i < s → j < s → (G.Adj (t i) (t j) ↔ i+1 = j ∨ j+1 = i)) → s ≤ m) :
    ∃ n, 2*d+2 ≤ n ∧ n ≤ m+1 ∧ ∃ c : ℕ → V, (∀ i < n, c i ∈ A) ∧
      (∀ i j, i < n → j < n → c i = c j → i = j) ∧
      (∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
        (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n))) := by
  classical
  let N := A.filter (G.Adj (f 0))
  let B := N.erase (f 1)
  have h01 : G.Adj (f 0) (f 1) := (adj 0 1 (by omega) (by omega)).mpr (by omega)
  have cB : B.card+1 = N.card := card_erase_add_one (mem_filter.mpr ⟨mem 1 (by omega),h01⟩)
  have dN : d ≤ N.card := degree
  have source (x : V) (hx : x ∈ B) : x ∈ A ∧ G.Adj x (f 0) := by
    obtain ⟨i,e⟩ := mem_filter.mp (mem_erase.mp hx).2
    exact ⟨i,e.symm⟩
  have fresh (x : V) (hx : x ∈ B) (i : ℕ) (hi : i < m) : x ≠ f i := by
    intro eq
    have e := (adj 0 i (by omega) hi).mp (eq ▸ (source x hx).2.symm)
    have hi1 : i = 1 := by omega
    exact (mem_erase.mp hx).1 (hi1 ▸ eq)
  have step (i : ℕ) (hi : i+1 < m) : G.Adj (f i) (f (i+1)) :=
    (adj i (i+1) (by omega) hi).mpr (by omega)
  have returns (x : V) (hx : x ∈ B) : ∃ i, 0 < i ∧ i < m ∧ G.Adj x (f i) := by
    by_contra! none
    obtain ⟨t,tm,ti,ta⟩ := extend_order mem inj adj (source x hx).1 (source x hx).2 (fresh x hx) none
    have := maximal (m+1) t tm ti ta
    omega
  let a := fun x => if hx : x ∈ B then Nat.find (returns x hx) else 0
  have spec (x : V) (hx : x ∈ B) : 0 < a x ∧ a x < m ∧ G.Adj x (f (a x)) := by
    simpa only [a,dif_pos hx] using Nat.find_spec (returns x hx)
  have first (x : V) (hx : x ∈ B) : 4 ≤ a x := by
    have h := hg.trans (attachment_depth (spec x hx).1 (spec x hx).2.1 inj step
      (fresh x hx) (source x hx).2 (spec x hx).2.2)
    have hn : 6 ≤ a x+2 := by exact_mod_cast h
    omega
  have sep (x : V) (hx : x ∈ B) (y : V) (hy : y ∈ B) (ne : x ≠ y) (le : a x ≤ a y) :
      a x + 2 ≤ a y := by
    have h := hg.trans (attachment_separation (spec x hx).1 le (spec y hy).2.1 ne inj step
      (fresh x hx) (fresh y hy) (source x hx).2 (source y hy).2 (spec x hx).2.2 (spec y hy).2.2)
    have hn : 6 ≤ a y-a x+4 := by exact_mod_cast h
    omega
  have last : ∃ x ∈ B, 2*d ≤ a x := by
    by_contra! short
    have h := (packing B a 2 (2*d) (by decide) (by omega) first short sep).1
    omega
  obtain ⟨x,hx,last⟩ := last
  have hj := (spec x hx).2.1
  have ends (i : ℕ) (hi : i < a x+1) : G.Adj x (f i) ↔ i = 0 ∨ i+1 = a x+1 := by
    constructor
    · intro e
      by_cases zero : i = 0
      · exact Or.inl zero
      · have hmin : a x ≤ i := by
          simpa only [a,dif_pos hx] using Nat.find_min' (returns x hx) (show 0 < i ∧ i < m ∧ G.Adj x (f i) from ⟨by omega,by omega,e⟩)
        exact Or.inr (by omega)
    · rintro (rfl|he)
      · exact (source x hx).2
      · have h : i = a x := by omega
        exact h ▸ (spec x hx).2.2
  obtain ⟨c,cm,ci,ca⟩ := Graph133.GirthEquality.close_path_to_cycle G A (a x+1) (by omega) f x
    (fun i hi => mem i (by omega)) (fun i j hi hj' => inj i j (by omega) (by omega))
    (fun i j hi hj' => adj i j (by omega) (by omega)) (source x hx).1
    (fun i hi => fresh x hx i (by omega)) ends
  exact ⟨a x+2,by omega,by omega,c,cm,ci,ca⟩

/-- An endpoint with enough neighbors extends. If every extension already
exceeds the maximum, the endpoint has degree at most d. -/
theorem high_end_extends [DecidableEq V] [DecidableRel G.Adj] (A : Finset V) (m d : ℕ)
    (hd : 2 ≤ d) (hm : 2 ≤ m) (cap : m ≤ 2*d+2) (hg : 6 ≤ G.egirth) (f : ℕ → V)
    (mem : ∀ i < m, f i ∈ A) (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (adj : ∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))
    (high : d < (A.filter (G.Adj (f 0))).card) :
    ∃ x ∈ A, G.Adj x (f 0) ∧ (∀ i < m,x ≠ f i) ∧ ∀ i, 0 < i → i < m → ¬G.Adj x (f i) := by
  rcases endpoint_options A 2 m (d+1) (by decide) hm (by omega) (by simpa using hg)
    f mem inj adj (by omega) with free | bad
  · exact free
  · omega


end Graph133.Girth

namespace Graph133.Girth

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]

theorem core_geometry [Fintype V] [Nontrivial V] (U : Finset V) (d : ℕ)
    (hd : 3 ≤ d) (hg : 6 ≤ G.egirth) (ne : U.Nonempty)
    (degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card) :
    ∃ m, 2*d+1 ≤ m ∧ m ≤ G.path ∧
      (∀ (s : ℕ) (f : ℕ → V), (∀ i < s, f i ∈ U) →
        (∀ i j, i < s → j < s → f i = f j → i = j) →
        (∀ i j, i < s → j < s → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) → s ≤ m) ∧
      ∃ n, 2*d+2 ≤ n ∧ n ≤ m+1 ∧ ∃ c : ℕ → V, (∀ i < n, c i ∈ U) ∧
        (∀ i j, i < n → j < n → c i = c j → i = j) ∧
        (∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
          (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n))) := by
  have seed := grow_to_bound U 2 d (by decide) (by omega) (by simpa using hg) ne degree
  have order : 2*(d-1)+3 = 2*d+1 := by omega
  rw [order] at seed
  obtain ⟨m,lower,upper,⟨f,mem,inj,adj⟩,maximal⟩ := longest_in_core U (2*d+1) seed
  exact ⟨m,lower,upper,maximal,long_induced_cycle_six U m d hd (by omega) hg f mem inj adj
    (degree _ (mem 0 (by omega))) maximal⟩

theorem max_start_low (U : Finset V) (m d : ℕ) (hd : 2 ≤ d) (hm : 2 ≤ m)
    (cap : m ≤ 2*d+2) (hg : 6 ≤ G.egirth)
    (degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card)
    (maximal : ∀ (s : ℕ) (g : ℕ → V), (∀ i < s, g i ∈ U) →
      (∀ i j, i < s → j < s → g i = g j → i = j) →
      (∀ i j, i < s → j < s → (G.Adj (g i) (g j) ↔ i+1 = j ∨ j+1 = i)) → s ≤ m)
    (f : ℕ → V) (mem : ∀ i < m, f i ∈ U)
    (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (adj : ∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) :
    (U.filter (G.Adj (f 0))).card = d := by
  have least := degree _ (mem 0 (by omega))
  by_contra ne
  obtain ⟨x,hx,h0,fr,cl⟩ := high_end_extends U m d hd hm cap hg f mem inj adj (by omega)
  obtain ⟨q,qm,qi,qa⟩ := extend_order mem inj adj hx h0 fr cl
  have := maximal (m+1) q qm qi qa
  omega

theorem near_max_tail_low (U : Finset V) (m d : ℕ) (hd : 2 ≤ d) (hm : 3 ≤ m)
    (cap : m ≤ 2*d+2) (hg : 6 ≤ G.egirth)
    (degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card)
    (maximal : ∀ (s : ℕ) (g : ℕ → V), (∀ i < s, g i ∈ U) →
      (∀ i j, i < s → j < s → g i = g j → i = j) →
      (∀ i j, i < s → j < s → (G.Adj (g i) (g j) ↔ i+1 = j ∨ j+1 = i)) → s ≤ m)
    (f : ℕ → V) (mem : ∀ i < m-1, f i ∈ U)
    (inj : ∀ i j, i < m-1 → j < m-1 → f i = f j → i = j)
    (adj : ∀ i j, i < m-1 → j < m-1 → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))
    (high : (U.filter (G.Adj (f 0))).card ≠ d) : (U.filter (G.Adj (f (m-2)))).card = d := by
  have least := degree _ (mem 0 (by omega))
  obtain ⟨x,hx,h0,fr,cl⟩ := high_end_extends U (m-1) d hd (by omega) (by omega) hg f mem inj adj (by omega)
  obtain ⟨q,qm,qi,qa,tail⟩ := extend_order_with_tail mem inj adj hx h0 fr cl
  have size : m-1+1 = m := by omega
  rw [size] at qm qi qa
  let t := fun i => q (m-1-i)
  have tm (i : ℕ) (hi : i < m) : t i ∈ U := qm _ (by omega)
  have ti (i j : ℕ) (hi : i < m) (hj : j < m) (eq : t i = t j) : i = j := by
    have h := qi (m-1-i) (m-1-j) (by omega) (by omega) eq
    omega
  have ta (i j : ℕ) (hi : i < m) (hj : j < m) : G.Adj (t i) (t j) ↔ i+1 = j ∨ j+1 = i := by
    change G.Adj (q _) (q _) ↔ _
    rw [qa _ _ (by omega) (by omega)]
    omega
  have low := max_start_low U m d hd (by omega) cap hg degree maximal t tm ti ta
  have first : t 0 = f (m-2) := by
    change q (m-1-0) = _
    rw [show m-1-0 = m-2+1 by omega,tail]
  rwa [first] at low


end Graph133.Girth

namespace Graph133.GirthSixCycle

open SimpleGraph Finset

/-- Every vertex of an induced cycle begins an induced path containing all
but its predecessor. The opposite endpoint is the vertex two places back. -/
theorem rotate_delete_predecessor {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (n : ℕ) (hn : 3 ≤ n) (c : ℕ → V)
    (hmem : ∀ i < n, c i ∈ A)
    (hinj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (hadj : ∀ i j, i < n → j < n →
      (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
        (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))
    (s : ℕ) (hs : s < n) :
    ∃ f : ℕ → V, (∀ i < n-1, f i ∈ A) ∧
      (∀ i j, i < n-1 → j < n-1 → f i = f j → i = j) ∧
      (∀ i j, i < n-1 → j < n-1 →
        (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) ∧
      f 0 = c s ∧ f (n-2) = c (if 2 ≤ s then s-2 else n+s-2) := by
  let idx (i : ℕ) : ℕ := if s+i < n then s+i else s+i-n
  let f (i : ℕ) : V := c (idx i)
  have hidx (i : ℕ) (hi : i < n-1) : idx i < n := by
    unfold idx
    split <;> omega
  have hindexInj (i j : ℕ) (hi : i < n-1) (hj : j < n-1)
      (e : idx i = idx j) : i = j := by
    by_cases hi' : s+i < n <;> by_cases hj' : s+j < n <;>
      simp [idx,hi',hj'] at e <;> omega
  have hindexAdj (i j : ℕ) (hi : i < n-1) (hj : j < n-1) :
      G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i := by
    change G.Adj (c (idx i)) (c (idx j)) ↔ _
    rw [hadj _ _ (hidx i hi) (hidx j hj)]
    by_cases hi' : s+i < n <;> by_cases hj' : s+j < n <;>
      simp [idx,hi',hj'] <;> omega
  refine ⟨f,fun i hi => hmem _ (hidx i hi),?_,hindexAdj,?_,?_⟩
  · intro i j hi hj e
    exact hindexInj i j hi hj (hinj _ _ (hidx i hi) (hidx j hj) e)
  · simp [f,idx,hs]
  · by_cases hs2 : 2 ≤ s
    · have hle : ¬ s+(n-2) < n := by omega
      have he : s+(n-2)-n = s-2 := by omega
      simp [f,idx,hs2,hle,he]
    · have hlt : s+(n-2) < n := by omega
      have he : s+(n-2) = n+s-2 := by omega
      change c (if s+(n-2) < n then s+(n-2) else s+(n-2)-n) =
        c (if 2 ≤ s then s-2 else n+s-2)
      rw [if_pos hlt,if_neg hs2,he]

/-- If a high endpoint of an induced cycle-minus-one path forces its
opposite endpoint to be low, and adjacent low vertices are forbidden,
then a large induced cycle cannot exist. Here high means not low. -/
theorem no_high_to_low_cycle {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (n : ℕ) (hn : 8 ≤ n) (c : ℕ → V)
    (hmem : ∀ i < n, c i ∈ A)
    (hinj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (hadj : ∀ i j, i < n → j < n →
      (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
        (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))
    (low : V → Prop)
    (hNoLowAdjacent : ∀ x y : V, x ∈ A → y ∈ A → G.Adj x y →
      low x → low y → False)
    (hEndpoint : ∀ f : ℕ → V, (∀ i < n-1, f i ∈ A) →
      (∀ i j, i < n-1 → j < n-1 → f i = f j → i = j) →
      (∀ i j, i < n-1 → j < n-1 →
        (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) →
      ¬ low (f 0) → low (f (n-2))) : False := by
  classical
  have backward (s : ℕ) (hs : s < n) (hs2 : 2 ≤ s) :
      ¬ low (c s) → low (c (s-2)) := by
    intro h
    obtain ⟨f,hfmem,hfinj,hfadj,hstart,hend⟩ :=
      rotate_delete_predecessor G A n (by omega) c hmem hinj hadj s hs
    have hhigh : ¬ low (f 0) := by rw [hstart]; exact h
    have hl := hEndpoint f hfmem hfinj hfadj hhigh
    rw [hend,if_pos hs2] at hl
    exact hl
  have interior_high (i : ℕ) (hi0 : 0 < i) (hi : i+1 < n) : ¬ low (c i) := by
    intro hLow
    have hprev : G.Adj (c (i-1)) (c i) :=
      (hadj (i-1) i (by omega) (by omega)).mpr (Or.inl (by omega))
    have hnext : G.Adj (c i) (c (i+1)) :=
      (hadj i (i+1) (by omega) hi).mpr (Or.inl rfl)
    have hHighPrev : ¬ low (c (i-1)) := fun h =>
      hNoLowAdjacent _ _ (hmem _ (by omega)) (hmem _ (by omega)) hprev h hLow
    have hHighNext : ¬ low (c (i+1)) := fun h =>
      hNoLowAdjacent _ _ (hmem _ (by omega)) (hmem _ hi) hnext hLow h
    have backwards := backward (i+1) hi (by omega) hHighNext
    have hEq : i+1-2 = i-1 := by omega
    rw [hEq] at backwards
    exact hHighPrev backwards
  have hHighOne := interior_high 1 (by omega) (by omega)
  have hHighThree := interior_high 3 (by omega) (by omega)
  exact hHighOne (backward 3 (by omega) (by omega) hHighThree)


/-- The image of an induced cycle is nonempty, lies in its ambient set,
and each of its vertices has exactly two neighbors within the image. -/
theorem cycle_image_degree_two {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (n : ℕ) (hn : 8 ≤ n) (c : ℕ → V)
    (hmem : ∀ i < n, c i ∈ A)
    (hinj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (hadj : ∀ i j, i < n → j < n →
      (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
        (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n))) :
    let C := (Finset.range n).image c
    C.Nonempty ∧ C ⊆ A ∧ ∀ v ∈ C, (C.filter (G.Adj v)).card = 2 := by
  classical
  let C := (range n).image c
  change C.Nonempty ∧ C ⊆ A ∧ ∀ v ∈ C, (C.filter (G.Adj v)).card = 2
  refine ⟨⟨c 0,mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩,?_,?_⟩
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact hmem i (mem_range.mp hi)
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have hi' : i < n := mem_range.mp hi
    let prev := if i = 0 then n-1 else i-1
    let next := if i+1 < n then i+1 else 0
    have hp : prev < n := by
      unfold prev
      split <;> omega
    have hq : next < n := by
      unfold next
      split <;> omega
    have hpq : prev ≠ next := by
      unfold prev next
      split <;> split <;> omega
    have hpair : c prev ≠ c next := fun e => hpq (hinj _ _ hp hq e)
    have hneighbor (j : ℕ) (hj : j < n) :
        G.Adj (c i) (c j) ↔ j = prev ∨ j = next := by
      rw [hadj i j hi' hj]
      unfold prev next
      split <;> split <;> omega
    have heq : C.filter (G.Adj (c i)) = {c prev,c next} := by
      ext v
      constructor
      · intro hv
        obtain ⟨hvC,hvAdj⟩ := mem_filter.mp hv
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hvC
        rcases (hneighbor j (mem_range.mp hj)).mp hvAdj with rfl | rfl <;> simp
      · intro hv
        simp only [mem_insert,mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact mem_filter.mpr ⟨mem_image.mpr ⟨prev,mem_range.mpr hp,rfl⟩,
            (hneighbor prev hp).mpr (Or.inl rfl)⟩
        · exact mem_filter.mpr ⟨mem_image.mpr ⟨next,mem_range.mpr hq,rfl⟩,
            (hneighbor next hq).mpr (Or.inr rfl)⟩
    rw [heq]
    simp [hpair]

end Graph133.GirthSixCycle

namespace Graph133.Girth

open SimpleGraph Finset Graph133.RadiusThreeDensity Graph133.GirthSixCycle
open scoped BigOperators

variable {V : Type} {G : SimpleGraph V}

/-- At girth at least six and path order at least seven, average degree
cannot exceed the path order minus three. -/
theorem girth_six_degree_bound [Fintype V] [DecidableEq V] [Nontrivial V]
    [DecidableRel G.Adj] (gap : 7 ≤ G.path) (hg : 6 ≤ G.egirth) :
    2*Nat.card G.edgeSet ≤ (G.path-3)*Fintype.card V := by
  classical
  by_contra! dense
  let k := G.path-3
  let d := k/2+1
  have hk : 4 ≤ k := by dsimp [k]; omega
  have hd : 3 ≤ d := by dsimp [d]; omega
  have hp : G.path = k+3 := by dsimp [k]; omega
  have parity : k = 2*(d-1) ∨ k = 2*d-1 := by
    dsimp [d]
    omega
  have hdense : k*Fintype.card V < 2*Nat.card G.edgeSet := dense
  obtain ⟨U,hU,hexcess,hminimal,hdegree⟩ := exists_minimal_core G k hdense
  have degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card := hdegree
  obtain ⟨m,hmLower,hmUpper,maximal,n,hnLower,hnUpper,c,cmem,cinj,cadj⟩ :=
    core_geometry U d (by omega) hg hU degree
  have cap : m ≤ 2*d+2 := by rcases parity with h | h <;> omega
  have hn8 : 8 ≤ n := by omega
  have allLow (hnm : n = m+1) (i : ℕ) (hi : i < n) :
      (U.filter (G.Adj (c i))).card = d := by
    obtain ⟨f,fmem,finj,fadj,hstart,_⟩ :=
      rotate_delete_predecessor G U n (by omega) c cmem cinj cadj i hi
    have he : n-1 = m := by omega
    rw [he] at fmem finj fadj
    have hl := max_start_low U m d (by omega) (by omega) cap hg
      degree maximal f fmem finj fadj
    rwa [hstart] at hl
  rcases parity with even | odd
  · have hnm : n = m+1 := by omega
    let C := (Finset.range n).image c
    have hCprops := cycle_image_degree_two G U n hn8 c cmem cinj cadj
    change C.Nonempty ∧ C ⊆ U ∧ ∀ v ∈ C, (C.filter (G.Adj v)).card = 2 at hCprops
    obtain ⟨hne,hsub,hdegC⟩ := hCprops
    have hdegU (v : V) (hv : v ∈ C) : (U.filter (G.Adj v)).card = d := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact allLow hnm i (Finset.mem_range.mp hi)
    rw [even] at hexcess hminimal
    exact minimal_even_excess_no_regular_cycle G d (by omega) U C hexcess
      hminimal hsub hne hdegU hdegC
  · rw [odd] at hexcess hminimal
    have noadj := minimal_odd_excess_no_adjacent_lows G d (by omega)
      U hexcess hminimal
    by_cases hnm : n = m+1
    · have h01 : G.Adj (c 0) (c 1) := (cadj 0 1 (by omega) (by omega)).mpr (by omega)
      exact noadj (c 0) (cmem 0 (by omega)) (c 1) (cmem 1 (by omega)) h01
        (allLow hnm 0 (by omega)) (allLow hnm 1 (by omega))
    · have hnEq : n = m := by omega
      apply no_high_to_low_cycle G U n hn8 c cmem cinj cadj
        (fun v => (U.filter (G.Adj v)).card = d)
      · intro x y hx hy hxy hdx hdy
        exact noadj x hx y hy hxy hdx hdy
      · intro f fmem finj fadj high
        rw [hnEq] at fmem finj fadj ⊢
        exact near_max_tail_low U m d (by omega) (by omega) cap hg
          degree maximal f fmem finj fadj high

end Graph133.Girth

end Graph133RadiusThreeH3R1H2R1Support

namespace OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    3 ≤ G.radius.toNat → 2 * G.radius.toNat - 1 ≤ G.path →
    G.radius.toNat + 4 ≤ G.path →
    (∃ v, G.path < G.radius.toNat + G.indepNeighborsCard v) →
    (G.path - G.radius.toNat) * Fintype.card α < 2 * Nat.card G.edgeSet →
    ¬ (G.path ≤ 8 ∧ ∃ c : Fin 9 → α, Function.Injective c ∧
      (∀ i j : Fin 9, G.Adj (c i) (c j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = 9) ∨ (j.val = 0 ∧ i.val + 1 = 9)) ∧
      (∀ v : α, (∀ i, v ≠ c i) → ∃ i, G.Adj v (c i))) →
    G.egirth < 6 →
    (G.radius.toNat : ℝ) + G.l ≤ (G.path : ℝ)

def H2 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    4 ≤ G.radius.toNat → 2 * G.radius.toNat - 1 ≤ G.path →
    G.radius.toNat + 4 ≤ G.path →
    (∃ v, G.path < G.radius.toNat + G.indepNeighborsCard v) →
    (G.path - G.radius.toNat) * Fintype.card α < 2 * Nat.card G.edgeSet →
    ¬ (G.path ≤ 8 ∧ ∃ c : Fin 9 → α, Function.Injective c ∧
      (∀ i j : Fin 9, G.Adj (c i) (c j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = 9) ∨ (j.val = 0 ∧ i.val + 1 = 9)) ∧
      (∀ v : α, (∀ i, v ≠ c i) → ∃ i, G.Adj v (c i))) →
    6 ≤ G.egirth → G.egirth < 8 →
    (7 ≤ G.egirth → 5 ≤ G.radius.toNat ∧ 3*((G.path-G.radius.toNat)/2)+4 ≤ G.path) →
    (G.radius.toNat : ℝ) + G.l ≤ (G.path : ℝ)

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H3_R1.H2 := by
  classical
  intro low high α instF instD instN G connected square radius pathLower gap witness dense excluded
  by_cases six : 6 ≤ G.egirth
  · have r4 : 4 ≤ G.radius.toNat := by
      by_contra! small
      have eq : G.radius.toNat = 3 := by omega
      rw [eq] at gap dense
      exact (Nat.not_lt_of_ge (Graph133RadiusThreeH3R1H2R1Support.Graph133.Girth.girth_six_degree_bound (by omega) six)) dense
    have short : G.egirth < 8 := by
      by_contra! eight
      obtain ⟨U,ne,_,_,degrees⟩ := Graph133RadiusThreeH3R1H2R1Support.Graph133.RadiusThreeDensity.exists_minimal_core G
        (G.path-G.radius.toNat) dense
      have bound := Graph133RadiusThreeH3R1H2R1Support.Graph133.Girth.strict_min_degree U 4 ((G.path-G.radius.toNat)/2+1)
        (by decide) (by omega) (by simpa using eight) ne degrees
      omega
    apply high G connected square r4 pathLower gap witness dense excluded six short
    intro seven
    have bound := Graph133RadiusThreeH3R1H2R1Support.Graph133.Girth.girth_seven_density_bound G.radius.toNat gap dense seven
    exact ⟨by omega,bound⟩
  · exact low G connected square radius pathLower gap witness dense excluded (lt_of_not_ge six)

end OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H3_R1_H2_R1
