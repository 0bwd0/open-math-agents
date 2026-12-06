import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R2

/-!
Select one edge from each spanning cycle. An unused vertex must have
a neighbor in the next cycle whose degree in the selected forest is
at most one. Adding this edge preserves both acyclicity and the degree
bound. The remaining edges of each spanning cycle form a spanning path.
-/
-- Credit: @DTitovAI

open SimpleGraph Finset LinearArboricityConjecture
open scoped Classical

private theorem ncard_neighbors {W : Type*} [Fintype W] (G : SimpleGraph W) (w : W) :
    (G.neighborSet w).ncard = G.degree w := by
  rw [Set.ncard_eq_toFinset_card', ← G.neighborFinset_def, card_neighborFinset_eq_degree]

private theorem choose_extension {W : Type*} [Fintype W] (F C : SimpleGraph W)
    (hsize : 2 * Nat.card F.edgeSet < Fintype.card W)
    (hF : ∀ w, F.degree w ≤ 2) (hC : ∀ w, C.degree w = 2) :
    ∃ u v, C.Adj u v ∧ F.degree u = 0 ∧ F.degree v ≤ 1 := by
  classical
  have hsize' : 2 * F.edgeFinset.card < Fintype.card W := by
    simpa only [edgeFinset_card, Nat.card_eq_fintype_card] using hsize
  let U : Finset W := univ.filter (fun w => F.degree w = 0)
  let S : Finset W := univ.filter (fun w => F.degree w ≠ 0)
  let B : Finset W := univ.filter (fun w => F.degree w = 2)
  have hpartition : U.card + S.card = Fintype.card W := by
    have hd : Disjoint U S := by
      refine Finset.disjoint_left.mpr fun w hU hS => ?_
      exact (mem_filter.mp hS).2 (mem_filter.mp hU).2
    have hc : U ∪ S = univ := by
      ext w
      by_cases h : F.degree w = 0 <;> simp [U, S, h]
    rw [← Finset.card_union_of_disjoint hd, hc, card_univ]
  have hsum : (∑ w, F.degree w) = S.card + B.card := by
    calc
      _ = ∑ w : W, ((if F.degree w ≠ 0 then 1 else 0) + (if F.degree w = 2 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro w _
        split_ifs <;> have := hF w <;> omega
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, S, B]
  rw [F.sum_degrees_eq_twice_card_edges] at hsum
  have hmore : B.card < U.card := by omega
  by_contra hn
  have forced (u v : W) (hU : u ∈ U) (huv : C.Adj u v) : v ∈ B := by
    have hu := (mem_filter.mp hU).2
    have hv : ¬ F.degree v ≤ 1 := fun h => hn ⟨u, v, huv, hu, h⟩
    exact mem_filter.mpr ⟨mem_univ v, by have := hF v; omega⟩
  let fromU : Finset (Σ _ : W, W) := U.sigma (fun w => C.neighborFinset w)
  let fromB : Finset (Σ _ : W, W) := B.sigma (fun w => C.neighborFinset w)
  have hcardU : fromU.card = U.card * 2 := by simp [fromU, card_sigma, card_neighborFinset_eq_degree, hC, Nat.mul_comm]
  have hcardB : fromB.card = B.card * 2 := by simp [fromB, card_sigma, card_neighborFinset_eq_degree, hC, Nat.mul_comm]
  have hle : fromU.card ≤ fromB.card := by
    let swap : (Σ _ : W, W) → (Σ _ : W, W) := fun p => ⟨p.2, p.1⟩
    apply Finset.card_le_card_of_injOn swap
    · rintro ⟨u, v⟩ huv
      obtain ⟨hu, hv⟩ := mem_sigma.mp (show (⟨u, v⟩ : Σ _ : W, W) ∈ fromU from huv)
      have hc := (C.mem_neighborFinset u v).mp hv
      exact mem_sigma.mpr ⟨forced u v hu hc, (C.mem_neighborFinset v u).mpr hc.symm⟩
    · exact (Function.LeftInverse.injective (g := swap) (f := swap) (fun p => by cases p; rfl)).injOn
  omega

private theorem add_at_unused {W : Type*} [Fintype W] (F : SimpleGraph W) {u v : W}
    (hne : u ≠ v) (hF : IsLinearForest F) (hu : F.degree u = 0) (hv : F.degree v ≤ 1) :
    IsLinearForest (F ⊔ SimpleGraph.edge u v) ∧
      Nat.card (F ⊔ SimpleGraph.edge u v).edgeSet = Nat.card F.edgeSet + 1 := by
  classical
  have hno : ¬ F.Adj u v := by
    intro h
    have hp := h.degree_pos_left
    omega
  have hnr : ¬ F.Reachable u v := by
    rintro ⟨p⟩
    cases p with
    | nil => exact hne rfl
    | cons h _ => exact (Nat.ne_of_gt h.degree_pos_left) hu
  refine ⟨⟨hF.1.sup_edge_of_not_reachable hnr, ?_⟩, ?_⟩
  swap
  · simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using F.card_edgeFinset_sup_edge hno hne
  intro w
  rw [ncard_neighbors, ← card_neighborFinset_eq_degree, neighborFinset_sup]
  have hin : (SimpleGraph.edge u v).neighborFinset w ⊆ {if w = u then v else u} := by
    intro z hz
    have he := (edge_adj _ _ _ _).mp (((SimpleGraph.edge u v).mem_neighborFinset w z).mp hz)
    rcases he.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    · simp [Ne.symm hne]
  have hle : ((SimpleGraph.edge u v).neighborFinset w).card ≤ 1 := by
    simpa using card_mono hin
  by_cases hw : w = u ∨ w = v
  · have hFw : F.degree w ≤ 1 := by rcases hw with rfl | rfl <;> omega
    exact (card_union_le _ _).trans (by rw [card_neighborFinset_eq_degree]; omega)
  · have he : (SimpleGraph.edge u v).neighborFinset w = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hw (((edge_adj _ _ _ _).mp (((SimpleGraph.edge u v).mem_neighborFinset w z).mp hz)).1.imp And.left And.left)
    rw [he, union_empty, card_neighborFinset_eq_degree, ← ncard_neighbors]
    exact hF.2 w

private theorem cut_cycle {W : Type*} [Fintype W] (C : SimpleGraph W)
    (hconnected : C.Connected) (hd : ∀ w, C.degree w = 2)
    {e : Sym2 W} (he : e ∈ C.edgeSet) : IsLinearForest (C.deleteEdges {e}) := by
  classical
  induction e using Sym2.ind with
  | h u v =>
      have hadj : C.Adj u v := he
      have hcycles : C.IsCycles := by
        intro w _
        rw [ncard_neighbors, hd]
      have hnonbridge : ¬ C.IsBridge s(u, v) := by
        rw [isBridge_iff]
        exact not_not_intro (hcycles.reachable_deleteEdges hadj)
      let D := C.deleteEdges {s(u, v)}
      have hcon : D.Connected := hconnected.connected_delete_edge_of_not_isBridge hnonbridge
      have hC : C.edgeFinset.card = Fintype.card W := by
        have hsum := C.sum_degrees_eq_twice_card_edges
        simp only [hd, Finset.sum_const, card_univ] at hsum
        change Fintype.card W * 2 = 2 * C.edgeFinset.card at hsum
        omega
      have hD : D.edgeFinset = C.edgeFinset.erase s(u, v) := by
        ext w
        simp only [D, mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff,
          Set.mem_singleton_iff, Finset.mem_erase, and_comm]
      have hcard : D.edgeFinset.card + 1 = Fintype.card W := by
        rw [hD, card_erase_add_one (mem_edgeFinset.mpr he), hC]
      have ht : D.IsTree :=
        isTree_iff_connected_and_card.mpr ⟨hcon, by
          simpa only [edgeFinset_card, Nat.card_eq_fintype_card] using hcard⟩
      refine ⟨ht.isAcyclic, fun w => ?_⟩
      have hsub : D.neighborSet w ⊆ C.neighborSet w := fun _ hx => (deleteEdges_adj.mp hx).1
      exact (Set.ncard_le_ncard hsub).trans (by rw [ncard_neighbors, hd])

private theorem range_snoc {X : Type*} {l : ℕ} (f : Fin l → X) (x : X) :
    Set.range (Fin.snoc f x) = Set.range f ∪ {x} := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Or.inr (by simp)
    · exact Or.inl ⟨j, by simp⟩
  · rintro (⟨i, rfl⟩ | h)
    · exact ⟨i.castSucc, by simp⟩
    · obtain rfl : y = x := h
      exact ⟨Fin.last l, by simp⟩

set_option maxHeartbeats 1800000 in
private theorem select_edges {W : Type*} [Fintype W] (k : ℕ)
    (C : Fin k → SimpleGraph W) (hsize : 2 * k < Fintype.card W)
    (hd : ∀ i w, (C i).degree w = 2) :
    ∃ e : Fin k → Sym2 W, (∀ i, e i ∈ (C i).edgeSet) ∧
      IsLinearForest (SimpleGraph.fromEdgeSet (Set.range e)) := by
  classical
  have go (l : ℕ) (hle : l ≤ k) :
      ∃ e : Fin l → Sym2 W, (∀ i, e i ∈ (C (i.castLE hle)).edgeSet) ∧
        IsLinearForest (SimpleGraph.fromEdgeSet (Set.range e)) ∧
        Nat.card (SimpleGraph.fromEdgeSet (Set.range e)).edgeSet = l := by
    induction l with
    | zero =>
        let e : Fin 0 → Sym2 W := fun i => i.elim0
        have he : Set.range e = ∅ := by simp
        refine ⟨e, fun i => i.elim0, ?_⟩
        rw [he, fromEdgeSet_empty]
        exact ⟨isLinearForest_bot, by simp⟩
    | succ l ih =>
        obtain ⟨e, he, hforest, hcard⟩ := ih (by omega)
        let F := SimpleGraph.fromEdgeSet (Set.range e)
        let i : Fin k := ⟨l, hle⟩
        have hFsize : 2 * Nat.card F.edgeSet < Fintype.card W := by
          change 2 * Nat.card (SimpleGraph.fromEdgeSet (Set.range e)).edgeSet < Fintype.card W
          rw [hcard]
          omega
        obtain ⟨u, v, hCuv, hu, hv⟩ := choose_extension F (C i) hFsize
          (fun w => by simpa only [ncard_neighbors] using hforest.2 w) (hd i)
        have hnext := add_at_unused F hCuv.ne hforest hu hv
        refine ⟨Fin.snoc e s(u, v), ?_, ?_⟩
        · intro j
          refine Fin.lastCases ?_ (fun h => ?_) j
          · have hi : (Fin.last l).castLE hle = i := Fin.ext rfl
            simpa only [Fin.snoc_last, hi] using (show s(u, v) ∈ (C i).edgeSet from hCuv)
          · have hi : h.castSucc.castLE hle = h.castLE (show l ≤ k by omega) := Fin.ext rfl
            simpa only [Fin.snoc_castSucc, hi] using he h
        · rw [range_snoc, fromEdgeSet_union]
          change IsLinearForest (F ⊔ SimpleGraph.edge u v) ∧
            Nat.card (F ⊔ SimpleGraph.edge u v).edgeSet = l + 1
          exact ⟨hnext.1, hnext.2.trans (congrArg (· + 1) hcard)⟩
  obtain ⟨e, he, hf, _⟩ := go k le_rfl
  exact ⟨e, by simpa using he, hf⟩

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R2.H1 := by
  classical
  intro W _ G _ k hsize hcycles
  obtain ⟨C, hC, huniq⟩ := hcycles
  obtain ⟨e, he, hF⟩ := select_edges k C hsize (fun i => (hC i).2.1)
  let F := SimpleGraph.fromEdgeSet (Set.range e)
  let cuts (i : Fin k) := (C i).deleteEdges {e i}
  let D : Fin (k + 1) → SimpleGraph W := Fin.snoc cuts F
  have chosen {u v : W} {i : Fin k} (h : e i = s(u, v)) : (C i).Adj u v := by
    have h' := he i
    rw [h] at h'
    exact h'
  have hlast (u v : W) : (D (Fin.last k)).Adj u v ↔ ∃ i, e i = s(u, v) := by
    simp only [D, Fin.snoc_last, F, fromEdgeSet_adj]
    constructor
    · intro h
      exact h.1
    · rintro ⟨i, hi⟩
      exact ⟨⟨i, hi⟩, (chosen hi).ne⟩
  have hcut (i : Fin k) (u v : W) :
      (D i.castSucc).Adj u v ↔ (C i).Adj u v ∧ s(u, v) ≠ e i := by
    simp [D, cuts]
  have hpieces (i : Fin (k + 1)) : IsLinearForest (D i) ∧ D i ≤ G := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · refine ⟨by simpa only [D, Fin.snoc_last] using hF, ?_⟩
      intro u v h
      obtain ⟨j, hj⟩ := (hlast u v).mp h
      exact (hC j).2.2 (chosen hj)
    · simp only [D, Fin.snoc_castSucc]
      exact ⟨cut_cycle (C j) (hC j).1 (hC j).2.1 (he j),
        (deleteEdges_le _).trans (hC j).2.2⟩
  refine ⟨D, hpieces, fun u v => ?_⟩
  constructor
  · intro huv
    obtain ⟨i, hi, hu⟩ := (huniq u v).mp huv
    by_cases hp : e i = s(u, v)
    · refine ⟨Fin.last k, (hlast u v).mpr ⟨i, hp⟩, ?_⟩
      intro j
      refine Fin.lastCases (fun _ => rfl) (fun l hl => ?_) j
      obtain ⟨hlc, hlno⟩ := (hcut l u v).mp hl
      have heq := hu l hlc
      subst l
      exact (hlno hp.symm).elim
    · refine ⟨i.castSucc, (hcut i u v).mpr ⟨hi, Ne.symm hp⟩, ?_⟩
      intro j
      refine Fin.lastCases ?_ (fun l hl => ?_) j
      · intro hj
        obtain ⟨l, hl⟩ := (hlast u v).mp hj
        have heq := hu l (chosen hl)
        exact (hp (by simpa only [heq] using hl)).elim
      · exact congrArg Fin.castSucc (hu l ((hcut l u v).mp hl).1)
  · rintro ⟨i, hi, _⟩
    exact (hpieces i).2 hi
