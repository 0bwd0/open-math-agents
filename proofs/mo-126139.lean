import OMAStatements.S_mo_126139

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical BigOperators

namespace Mo126139Proof

open OMA.S_mo_126139

/-! ## Section 1: Elementary algebraic bounds -/

private lemma one_add_pow_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ d : ℕ, (1 + x) ^ d - 1 ≤ ((2 : ℝ) ^ d - 1) * x
  | 0 => by simp
  | d + 1 => by
    have ih := one_add_pow_sub_one_le hx0 hx1 d
    have hpow : 0 ≤ (1 + x) ^ d - 1 := by
      have : (1 : ℝ) ≤ (1 + x) ^ d := one_le_pow₀ (by linarith)
      linarith
    calc
      (1 + x) ^ (d + 1) - 1 = (1 + x) * ((1 + x) ^ d - 1) + x := by ring
      _ ≤ 2 * (((2 : ℝ) ^ d - 1) * x) + x := by
        have h1 : (1 + x) * ((1 + x) ^ d - 1) ≤ 2 * (((2 : ℝ) ^ d - 1) * x) :=
          mul_le_mul (by linarith) ih hpow (by norm_num)
        linarith
      _ = ((2 : ℝ) ^ (d + 1) - 1) * x := by ring

private lemma inv_one_sub_pow_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (d : ℕ) :
    1 ≤ ((1 - p)⁻¹) ^ d ∧
    ((1 - p)⁻¹) ^ d ≤ (2 : ℝ) ^ d ∧
    ((1 - p)⁻¹) ^ d - 1 ≤ (2 : ℝ) ^ (d + 1) * p := by
  have h1p : 0 < 1 - p := by linarith
  set x := p / (1 - p)
  have hx0 : 0 ≤ x := div_nonneg hp0 h1p.le
  have hx2p : x ≤ 2 * p := by
    rw [div_le_iff₀ h1p]
    nlinarith
  have hx1 : x ≤ 1 := by linarith
  have hinv : (1 - p)⁻¹ = 1 + x := by
    dsimp only [x]
    field_simp [h1p.ne']
    ring
  rw [hinv]
  refine ⟨one_le_pow₀ (by linarith), pow_le_pow_left₀ (by linarith) (by linarith) d, ?_⟩
  have h1 := one_add_pow_sub_one_le hx0 hx1 d
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  calc
    (1 + x) ^ d - 1 ≤ ((2 : ℝ) ^ d - 1) * x := h1
    _ ≤ (2 : ℝ) ^ d * (2 * p) := by nlinarith
    _ = (2 : ℝ) ^ (d + 1) * p := by ring

private lemma choose_le_pow (n m : ℕ) : n.choose m ≤ n ^ m := by
  calc
    n.choose m ≤ n.descFactorial m := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact Nat.div_le_self _ _
    _ ≤ n ^ m := Nat.descFactorial_le_pow n m

/-! ## Section 2: Graph edge count vs connected components -/

private lemma card_le_edgeFinset_add_cc {W : Type*} [Fintype W] (G : SimpleGraph W) :
    Fintype.card W ≤ G.edgeFinset.card + Fintype.card G.ConnectedComponent := by
  induction h : G.edgeFinset.card using Nat.strong_induction_on generalizing G with
  | _ m ih =>
    by_cases hempty : G.edgeFinset = ∅
    · have hnoAdj : ∀ x y : W, ¬ G.Adj x y := by
        intro x y hadj
        have hmem : s(x, y) ∈ G.edgeFinset := by
          simpa [SimpleGraph.mem_edgeFinset] using hadj
        rw [hempty] at hmem
        exact Finset.notMem_empty _ hmem
      have hinj : Function.Injective (fun w : W => G.connectedComponentMk w) := by
        intro u v huv
        have hr : G.Reachable u v := SimpleGraph.ConnectedComponent.exact huv
        rcases hr with ⟨p⟩
        cases p with
        | nil => rfl
        | cons hadj _ => exact False.elim (hnoAdj _ _ hadj)
      exact Nat.le_trans (Fintype.card_le_of_injective _ hinj) (Nat.le_add_left _ _)
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨u, v, rfl⟩ : ∃ u v : W, e = s(u, v) := by
        induction e using Sym2.ind with
        | _ u v => exact ⟨u, v, rfl⟩
      set G' : SimpleGraph W := G.deleteEdges {s(u, v)}
      have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
      have hedge' : G'.edgeFinset = G.edgeFinset.erase s(u, v) := by
        ext x
        simp only [G', Finset.mem_erase, SimpleGraph.mem_edgeFinset,
          SimpleGraph.edgeSet_deleteEdges, Set.mem_diff, Set.mem_singleton_iff]
        tauto
      have hcard' : G'.edgeFinset.card + 1 = G.edgeFinset.card := by
        rw [hedge', Finset.card_erase_add_one he]
      have hih : Fintype.card W ≤ G'.edgeFinset.card + Fintype.card G'.ConnectedComponent := by
        convert ih G'.edgeFinset.card (by omega) G' (by convert rfl)
      let g : G'.ConnectedComponent → G.ConnectedComponent :=
        SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
      have hwalk : ∀ {a b : W} (p : G.Walk a b),
          G'.Reachable a b ∨
            ((G'.Reachable a u ∨ G'.Reachable a v) ∧ (G'.Reachable b u ∨ G'.Reachable b v)) := by
        intro a b p
        induction p with
        | nil => exact Or.inl SimpleGraph.Reachable.rfl
        | @cons x y z hxy q ihq =>
          by_cases hsame : s(x, y) = s(u, v)
          · have hxy' : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
              simpa [Sym2.eq_iff] using hsame
            have hax : G'.Reachable x u ∨ G'.Reachable x v := by
              rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl SimpleGraph.Reachable.rfl
              · exact Or.inr SimpleGraph.Reachable.rfl
            have hay : G'.Reachable y u ∨ G'.Reachable y v := by
              rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr SimpleGraph.Reachable.rfl
              · exact Or.inl SimpleGraph.Reachable.rfl
            rcases ihq with hq | ⟨_, hbz⟩
            · exact Or.inr ⟨hax, hay.imp (fun h => hq.symm.trans h) (fun h => hq.symm.trans h)⟩
            · exact Or.inr ⟨hax, hbz⟩
          · have hxy' : G'.Adj x y := ⟨hxy, fun h => hsame (Set.mem_singleton_iff.mp h.1)⟩
            have hrxy : G'.Reachable x y := SimpleGraph.Adj.reachable hxy'
            rcases ihq with hq | ⟨hy, hbz⟩
            · exact Or.inl (hrxy.trans hq)
            · exact Or.inr ⟨hy.imp (hrxy.trans) (hrxy.trans), hbz⟩
      have hinjOn : Set.InjOn g (Finset.univ.erase (G'.connectedComponentMk v) : Set _) := by
        intro C1 hC1 C2 hC2 hEq
        have hC1v : C1 ≠ G'.connectedComponentMk v :=
          (Finset.mem_erase.mp (Finset.mem_coe.mp hC1)).1
        have hC2v : C2 ≠ G'.connectedComponentMk v :=
          (Finset.mem_erase.mp (Finset.mem_coe.mp hC2)).1
        obtain ⟨a, ha⟩ := Quot.exists_rep C1
        obtain ⟨b, hb⟩ := Quot.exists_rep C2
        have ha' : G'.connectedComponentMk a = C1 := ha
        have hb' : G'.connectedComponentMk b = C2 := hb
        rw [← ha'] at hC1v hEq ⊢
        rw [← hb'] at hC2v hEq ⊢
        have hGab : G.Reachable a b := SimpleGraph.ConnectedComponent.exact hEq
        rcases hGab with ⟨p⟩
        rcases hwalk p with hG'ab | ⟨ha, hb⟩
        · exact SimpleGraph.ConnectedComponent.sound hG'ab
        · have hau : G'.Reachable a u :=
            ha.resolve_right (fun h => hC1v (SimpleGraph.ConnectedComponent.sound h))
          have hbu : G'.Reachable b u :=
            hb.resolve_right (fun h => hC2v (SimpleGraph.ConnectedComponent.sound h))
          exact SimpleGraph.ConnectedComponent.sound (hau.trans hbu.symm)
      have hcc_le : Fintype.card G'.ConnectedComponent ≤ Fintype.card G.ConnectedComponent + 1 := by
        have h1 : (Finset.univ.erase (G'.connectedComponentMk v)).card ≤
            Fintype.card G.ConnectedComponent := by
          calc
            (Finset.univ.erase (G'.connectedComponentMk v)).card
                = ((Finset.univ.erase (G'.connectedComponentMk v)).image g).card :=
              (Finset.card_image_of_injOn hinjOn).symm
            _ ≤ Finset.univ.card := Finset.card_le_univ _
            _ = Fintype.card G.ConnectedComponent := rfl
        have h2 : (Finset.univ.erase (G'.connectedComponentMk v)).card + 1 =
            Fintype.card G'.ConnectedComponent :=
          Finset.card_erase_add_one (Finset.mem_univ _)
        omega
      omega

/-! ## Section 3: Exact embedding characterization of `IsRootedBallIso` -/

section TreeSetup

variable {V : Type} [Fintype V] (T : SimpleGraph V) (o : V) (r : ℕ)

private noncomputable def interior : Finset V :=
  Finset.univ.filter (fun x => T.dist o x < r)

private noncomputable def nonEdgeFinset : Finset {e : Sym2 V // ¬ e.IsDiag} :=
  Finset.univ.filter (fun e => e.1 ∉ T.edgeSet)

private noncomputable def presentEdges {n : ℕ} (φ : V ↪ Fin n) : Finset (Edge n) :=
  Finset.univ.filter (fun e => ∃ x y : V, T.Adj x y ∧ s(φ x, φ y) = e.1)

private noncomputable def absentInternal {n : ℕ} (φ : V ↪ Fin n) : Finset (Edge n) :=
  Finset.univ.filter (fun e => ∃ x y : V, x ≠ y ∧ ¬ T.Adj x y ∧ s(φ x, φ y) = e.1)

private noncomputable def absentExternal {n : ℕ} (φ : V ↪ Fin n) : Finset (Edge n) :=
  Finset.univ.filter (fun e =>
    ∃ x : V, T.dist o x < r ∧ ∃ w : Fin n, w ∉ Set.range φ ∧ s(φ x, w) = e.1)

private noncomputable def absentEdges {n : ℕ} (φ : V ↪ Fin n) : Finset (Edge n) :=
  absentInternal T φ ∪ absentExternal T o r φ

private noncomputable def rangeFinset {n : ℕ} (φ : V ↪ Fin n) : Finset (Fin n) :=
  Finset.univ.image φ

private noncomputable def interiorImage {n : ℕ} (φ : V ↪ Fin n) : Finset (Fin n) :=
  (interior T o r).image φ

private def Good {n : ℕ} (e : Edge n → Bool) (φ : V ↪ Fin n) : Prop :=
  (∀ ed ∈ presentEdges T φ, e ed = true) ∧
  (∀ ed ∈ absentEdges T o r φ, e ed = false)

private lemma mem_rangeFinset_iff {n : ℕ} (φ : V ↪ Fin n) (w : Fin n) :
    w ∈ rangeFinset φ ↔ w ∈ Set.range φ := by
  simp [rangeFinset]

private lemma mem_presentEdges_iff {n : ℕ} (φ : V ↪ Fin n) (ed : Edge n) :
    ed ∈ presentEdges T φ ↔ ∃ x y : V, T.Adj x y ∧ s(φ x, φ y) = ed.1 := by
  simp [presentEdges]

private lemma mem_absentEdges_iff {n : ℕ} (φ : V ↪ Fin n) (ed : Edge n) :
    ed ∈ absentEdges T o r φ ↔
      (∃ x y : V, x ≠ y ∧ ¬ T.Adj x y ∧ s(φ x, φ y) = ed.1) ∨
      (∃ x : V, T.dist o x < r ∧ ∃ w : Fin n, w ∉ Set.range φ ∧ s(φ x, w) = ed.1) := by
  simp [absentEdges, absentInternal, absentExternal]

private lemma disjoint_present_absent {n : ℕ} (φ : V ↪ Fin n) :
    Disjoint (presentEdges T φ) (absentEdges T o r φ) := by
  rw [Finset.disjoint_left]
  intro ed hp ha
  rw [mem_presentEdges_iff] at hp
  rw [mem_absentEdges_iff] at ha
  rcases hp with ⟨x, y, hxy, he1⟩
  rcases ha with ⟨x', y', _, hnadj, he2⟩ | ⟨x', _, w, hw, he2⟩
  · have hEq : s(φ x, φ y) = s(φ x', φ y') := he1.trans he2.symm
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnadj (φ.injective h1 ▸ φ.injective h2 ▸ hxy)
    · exact hnadj (φ.injective h1 ▸ φ.injective h2 ▸ hxy.symm)
  · have hEq : s(φ x, φ y) = s(φ x', w) := he1.trans he2.symm
    have hmem : w ∈ s(φ x, φ y) := by rw [hEq]; exact Sym2.mem_mk_right _ _
    simp only [Sym2.mem_iff] at hmem
    rcases hmem with rfl | rfl
    · exact hw ⟨x, rfl⟩
    · exact hw ⟨y, rfl⟩

private lemma card_presentEdges {n : ℕ} (φ : V ↪ Fin n) :
    (presentEdges T φ).card = T.edgeFinset.card := by
  symm
  refine Finset.card_bij
    (fun (e : Sym2 V) (he : e ∈ T.edgeFinset) =>
      (⟨Sym2.map φ e, by
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : T.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he
          simpa [Sym2.map_pair_eq] using φ.injective.ne hxy.ne⟩ : Edge n))
    ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : T.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he
      rw [mem_presentEdges_iff]
      exact ⟨x, y, hxy, by simp [Sym2.map_pair_eq]⟩
  · intro e1 _ e2 _ h
    have hval : Sym2.map φ e1 = Sym2.map φ e2 := congrArg Subtype.val h
    induction e1 using Sym2.ind with
    | _ x1 y1 =>
      induction e2 using Sym2.ind with
      | _ x2 y2 =>
        simp only [Sym2.map_pair_eq, Sym2.eq_iff] at hval ⊢
        rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨φ.injective h1, φ.injective h2⟩
        · exact Or.inr ⟨φ.injective h1, φ.injective h2⟩
  · intro ed hed
    rw [mem_presentEdges_iff] at hed
    rcases hed with ⟨x, y, hxy, heq⟩
    refine ⟨s(x, y), by simpa [SimpleGraph.mem_edgeFinset] using hxy, ?_⟩
    exact Subtype.ext (by simpa [Sym2.map_pair_eq] using heq)

private lemma card_absentEdges {n : ℕ} (φ : V ↪ Fin n) :
    (absentEdges T o r φ).card =
      (nonEdgeFinset T).card + (interior T o r).card * (n - Fintype.card V) := by
  have hdisj : Disjoint (absentInternal T φ) (absentExternal T o r φ) := by
    rw [Finset.disjoint_left]
    intro ed h1 h2
    simp only [absentInternal, absentExternal, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨x, y, _, _, he1⟩
    rcases h2 with ⟨x', _, w, hw, he2⟩
    have hmem : w ∈ s(φ x, φ y) := by rw [he1, ← he2]; exact Sym2.mem_mk_right _ _
    simp only [Sym2.mem_iff] at hmem
    rcases hmem with rfl | rfl
    · exact hw ⟨x, rfl⟩
    · exact hw ⟨y, rfl⟩
  rw [absentEdges, Finset.card_union_of_disjoint hdisj]
  congr 1
  · symm
    refine Finset.card_bij
      (fun (e : {e : Sym2 V // ¬ e.IsDiag}) (_ : e ∈ nonEdgeFinset T) =>
        (⟨Sym2.map φ e.1, by
          rcases e with ⟨e, hnd⟩
          induction e using Sym2.ind with
          | _ x y =>
            have hne : x ≠ y := by simpa using hnd
            simpa [Sym2.map_pair_eq] using φ.injective.ne hne⟩ : Edge n))
      ?_ ?_ ?_
    · intro e he
      rcases e with ⟨e, hnd⟩
      induction e using Sym2.ind with
      | _ x y =>
        simp only [nonEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_edgeSet] at he
        have hne : x ≠ y := by simpa using hnd
        simp only [absentInternal, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x, y, hne, he, by simp [Sym2.map_pair_eq]⟩
    · intro e1 _ e2 _ h
      rcases e1 with ⟨e1, _⟩
      rcases e2 with ⟨e2, _⟩
      apply Subtype.ext
      have hval : Sym2.map φ e1 = Sym2.map φ e2 := congrArg Subtype.val h
      induction e1 using Sym2.ind with
      | _ x1 y1 =>
        induction e2 using Sym2.ind with
        | _ x2 y2 =>
          simp only [Sym2.map_pair_eq, Sym2.eq_iff] at hval ⊢
          rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨φ.injective h1, φ.injective h2⟩
          · exact Or.inr ⟨φ.injective h1, φ.injective h2⟩
    · intro ed hed
      simp only [absentInternal, Finset.mem_filter, Finset.mem_univ, true_and] at hed
      rcases hed with ⟨x, y, hne, hnadj, heq⟩
      refine ⟨⟨s(x, y), by simpa using hne⟩, ?_, ?_⟩
      · simp [nonEdgeFinset, SimpleGraph.mem_edgeSet, hnadj]
      · exact Subtype.ext (by simpa [Sym2.map_pair_eq] using heq)
  · have hcomp : (Finset.univ \ rangeFinset φ).card = n - Fintype.card V := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        rangeFinset, Finset.card_image_of_injective _ φ.injective, Finset.card_univ]
    rw [← hcomp, ← Finset.card_product]
    symm
    refine Finset.card_bij
      (fun (p : V × Fin n) (hp : p ∈ (interior T o r) ×ˢ (Finset.univ \ rangeFinset φ)) =>
        (⟨s(φ p.1, p.2), by
          have hw : p.2 ∉ Set.range φ := by
            rw [Finset.mem_product, Finset.mem_sdiff] at hp
            simpa [mem_rangeFinset_iff] using hp.2.2
          simpa using fun h => hw ⟨p.1, h⟩⟩ : Edge n))
      ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Finset.mem_sdiff] at hp
      have hx : T.dist o p.1 < r := by simpa [interior] using hp.1
      have hw : p.2 ∉ Set.range φ := by simpa [mem_rangeFinset_iff] using hp.2.2
      simp only [absentExternal, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p.1, hx, p.2, hw, rfl⟩
    · intro p1 hp1 p2 hp2 h
      have hEq : s(φ p1.1, p1.2) = s(φ p2.1, p2.2) := congrArg Subtype.val h
      rw [Finset.mem_product, Finset.mem_sdiff] at hp1 hp2
      have hw1 : p1.2 ∉ Set.range φ := by simpa [mem_rangeFinset_iff] using hp1.2.2
      have hw2 : p2.2 ∉ Set.range φ := by simpa [mem_rangeFinset_iff] using hp2.2.2
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (φ.injective h1) h2
      · exact False.elim (hw2 ⟨p1.1, h1⟩)
    · intro ed hed
      simp only [absentExternal, Finset.mem_filter, Finset.mem_univ, true_and] at hed
      rcases hed with ⟨x, hx, w, hw, heq⟩
      refine ⟨(x, w), ?_, Subtype.ext heq⟩
      rw [Finset.mem_product, Finset.mem_sdiff]
      exact ⟨by simpa [interior] using hx, Finset.mem_univ _, by simpa [mem_rangeFinset_iff] using hw⟩

private lemma good_iff_graph {n : ℕ} (e : Edge n → Bool) (φ : V ↪ Fin n) :
    Good T o r e φ ↔
      (∀ x y : V, (graphOfEdges e).Adj (φ x) (φ y) ↔ T.Adj x y) ∧
      (∀ x : V, T.dist o x < r → ∀ w : Fin n, w ∉ Set.range φ →
        ¬ (graphOfEdges e).Adj (φ x) w) := by
  constructor
  · rintro ⟨hp, ha⟩
    refine ⟨fun x y => ⟨?_, ?_⟩, fun x hx w hw hadj => ?_⟩
    · rintro ⟨hne, he⟩
      by_contra hnadj
      have hxy : x ≠ y := fun h => hne (congrArg φ h)
      have hmem : (⟨s(φ x, φ y), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Edge n) ∈ absentEdges T o r φ := by
        rw [mem_absentEdges_iff]
        exact Or.inl ⟨x, y, hxy, hnadj, rfl⟩
      have hf := ha _ hmem
      rw [he] at hf
      exact Bool.noConfusion hf
    · intro hxy
      have hne : φ x ≠ φ y := φ.injective.ne hxy.ne
      refine ⟨hne, hp ⟨s(φ x, φ y), Sym2.mk_isDiag_iff.not.mpr hne⟩ ?_⟩
      rw [mem_presentEdges_iff]
      exact ⟨x, y, hxy, rfl⟩
    · rcases hadj with ⟨hne, he⟩
      have hmem : (⟨s(φ x, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Edge n) ∈ absentEdges T o r φ := by
        rw [mem_absentEdges_iff]
        exact Or.inr ⟨x, hx, w, hw, rfl⟩
      have hf := ha _ hmem
      rw [he] at hf
      exact Bool.noConfusion hf
  · rintro ⟨hadj, hext⟩
    refine ⟨fun ed hed => ?_, fun ed hed => ?_⟩
    · rw [mem_presentEdges_iff] at hed
      rcases hed with ⟨x, y, hxy, heq⟩
      have hG := (hadj x y).mpr hxy
      rcases hG with ⟨hne, he⟩
      have hsub : (⟨s(φ x, φ y), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Edge n) = ed := Subtype.ext heq
      rwa [← hsub]
    · rw [mem_absentEdges_iff] at hed
      rcases hed with ⟨x, y, hne, hnadj, heq⟩ | ⟨x, hx, w, hw, heq⟩
      · have hne' : φ x ≠ φ y := φ.injective.ne hne
        have hnot : ¬ (graphOfEdges e).Adj (φ x) (φ y) := fun h => hnadj ((hadj x y).mp h)
        have hsub : (⟨s(φ x, φ y), Sym2.mk_isDiag_iff.not.mpr hne'⟩ : Edge n) = ed := Subtype.ext heq
        rw [← hsub]
        cases hval : e ⟨s(φ x, φ y), Sym2.mk_isDiag_iff.not.mpr hne'⟩
        · rfl
        · exact False.elim (hnot ⟨hne', hval⟩)
      · have hne' : φ x ≠ w := fun h => hw ⟨x, h⟩
        have hnot := hext x hx w hw
        have hsub : (⟨s(φ x, w), Sym2.mk_isDiag_iff.not.mpr hne'⟩ : Edge n) = ed := Subtype.ext heq
        rw [← hsub]
        cases hval : e ⟨s(φ x, w), Sym2.mk_isDiag_iff.not.mpr hne'⟩
        · rfl
        · exact False.elim (hnot ⟨hne', hval⟩)

private lemma walk_map_of_good {n : ℕ} {e : Edge n → Bool} {φ : V ↪ Fin n}
    (hgood : Good T o r e φ) {x y : V} (p : T.Walk x y) :
    ∃ q : (graphOfEdges e).Walk (φ x) (φ y), q.length = p.length := by
  have hadj := ((good_iff_graph T o r e φ).mp hgood).1
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons a b c hab p' ih =>
    rcases ih with ⟨q, hq⟩
    exact ⟨SimpleGraph.Walk.cons ((hadj a b).mpr hab) q, by simp [hq]⟩

private lemma ballVerts_eq_range_of_good {n : ℕ} (hTree : T.IsTree)
    (hgen : ∀ x : V, T.dist o x ≤ r) {e : Edge n → Bool} {φ : V ↪ Fin n}
    (hgood : Good T o r e φ) :
    ballVerts (graphOfEdges e) (φ o) r = Set.range φ := by
  have ⟨hadj, hext⟩ := (good_iff_graph T o r e φ).mp hgood
  ext w
  constructor
  · rintro ⟨p, hp⟩
    have hstep : ∀ {u w' : Fin n} (q : (graphOfEdges e).Walk u w') (x : V),
        u = φ x → T.dist o x + q.length ≤ r → w' ∈ Set.range φ := by
      intro u w' q
      induction q with
      | nil =>
        intro x hx _
        exact ⟨x, hx.symm⟩
      | @cons a b c hab q' ih =>
        intro x hx hlen
        subst hx
        have hxlt : T.dist o x < r := by simp only [SimpleGraph.Walk.length_cons] at hlen; omega
        have hb : b ∈ Set.range φ := by
          by_contra hnb
          exact hext x hxlt b hnb hab
        rcases hb with ⟨x', rfl⟩
        have hTxx' : T.Adj x x' := (hadj x x').mp hab
        have hdist : T.dist o x' ≤ T.dist o x + 1 := by
          obtain ⟨p', hp'⟩ := hTree.connected.exists_walk_length_eq_dist o x
          have hle := SimpleGraph.dist_le (p'.append (SimpleGraph.Walk.cons hTxx' .nil))
          simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_nil] at hle
          omega
        exact ih x' rfl (by simp only [SimpleGraph.Walk.length_cons] at hlen; omega)
    exact hstep p o rfl (by simpa using hp)
  · rintro ⟨x, rfl⟩
    obtain ⟨p, hp⟩ := hTree.connected.exists_walk_length_eq_dist o x
    obtain ⟨q, hq⟩ := walk_map_of_good T o r hgood p
    exact ⟨q, by rw [hq, hp]; exact hgen x⟩

private noncomputable def rootedAutFinset : Finset (Equiv.Perm V) :=
  Finset.univ.filter (fun σ : Equiv.Perm V =>
    σ o = o ∧ ∀ x y : V, T.Adj (σ x) (σ y) ↔ T.Adj x y)

private lemma rootedAutFinset_card_pos : 0 < (rootedAutFinset T o).card := by
  refine Finset.card_pos.mpr ⟨Equiv.refl V, ?_⟩
  simp [rootedAutFinset]

private lemma dist_aut_eq (hTree : T.IsTree) {σ : Equiv.Perm V}
    (hσ : σ ∈ rootedAutFinset T o) (x : V) :
    T.dist o (σ x) = T.dist o x := by
  simp only [rootedAutFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  rcases hσ with ⟨hσo, hσadj⟩
  have hmap : ∀ (τ : Equiv.Perm V), (∀ a b, T.Adj (τ a) (τ b) ↔ T.Adj a b) →
      ∀ {a b : V} (p : T.Walk a b), ∃ q : T.Walk (τ a) (τ b), q.length = p.length := by
    intro τ hτ a b p
    induction p with
    | nil => exact ⟨.nil, rfl⟩
    | @cons u v w huv p' ih =>
      rcases ih with ⟨q, hq⟩
      exact ⟨.cons ((hτ u v).mpr huv) q, by simp [hq]⟩
  have hle1 : T.dist o (σ x) ≤ T.dist o x := by
    obtain ⟨p, hp⟩ := hTree.connected.exists_walk_length_eq_dist o x
    obtain ⟨q, hq⟩ := hmap σ hσadj p
    calc
      T.dist o (σ x) = T.dist (σ o) (σ x) := by rw [hσo]
      _ ≤ q.length := SimpleGraph.dist_le q
      _ = T.dist o x := hq.trans hp
  have hle2 : T.dist o x ≤ T.dist o (σ x) := by
    obtain ⟨p, hp⟩ := hTree.connected.exists_walk_length_eq_dist o (σ x)
    have hσsymm : ∀ a b, T.Adj (σ.symm a) (σ.symm b) ↔ T.Adj a b := by
      intro a b
      have := hσadj (σ.symm a) (σ.symm b)
      simpa using this.symm
    obtain ⟨q, hq⟩ := hmap σ.symm hσsymm p
    have hσo' : σ.symm o = o := σ.symm_apply_eq.mpr hσo.symm
    have h1 : T.dist (σ.symm o) (σ.symm (σ x)) ≤ q.length := SimpleGraph.dist_le q
    simpa [hσo', hq, hp] using h1
  omega

private lemma card_good_at_vertex {n : ℕ} (hTree : T.IsTree) (hgen : ∀ x : V, T.dist o x ≤ r)
    (e : Edge n → Bool) (v : Fin n) :
    (Finset.univ.filter (fun φ : V ↪ Fin n => φ o = v ∧ Good T o r e φ)).card =
      if IsRootedBallIso (graphOfEdges e) v r T o then (rootedAutFinset T o).card else 0 := by
  set G := graphOfEdges e
  by_cases hiso : IsRootedBallIso G v r T o
  · rw [if_pos hiso]
    rcases hiso with ⟨iso, hiso_o⟩
    let φ₀ : V ↪ Fin n :=
      ⟨fun x => (iso.symm x).1, fun x y h => iso.symm.injective (Subtype.ext h)⟩
    have hφ₀o : φ₀ o = v := by
      have : iso.symm o = ⟨v, SimpleGraph.Walk.nil, Nat.zero_le r⟩ := by
        rw [← hiso_o]; simp
      exact congrArg Subtype.val this
    have hrange₀ : Set.range φ₀ = ballVerts G v r := by
      ext w
      constructor
      · rintro ⟨x, rfl⟩; exact (iso.symm x).2
      · intro hw
        refine ⟨iso ⟨w, hw⟩, ?_⟩
        show (iso.symm (iso ⟨w, hw⟩)).1 = w
        simp
    have hgood₀ : Good T o r e φ₀ := by
      rw [good_iff_graph]
      refine ⟨fun x y => ?_, fun x hx w hw hadj => ?_⟩
      · exact iso.symm.map_rel_iff (a := x) (b := y)
      · obtain ⟨p, hp⟩ := hTree.connected.exists_walk_length_eq_dist o x
        have hmap_ind : ∀ {a b : V} (q : T.Walk a b),
            ∃ q' : G.Walk (φ₀ a) (φ₀ b), q'.length = q.length := by
          intro a b q
          induction q with
          | nil => exact ⟨.nil, rfl⟩
          | @cons u1 u2 u3 hu q' ih =>
            rcases ih with ⟨r', hr'⟩
            have hadj' : G.Adj (φ₀ u1) (φ₀ u2) :=
              (iso.symm.map_rel_iff (a := u1) (b := u2)).mpr hu
            exact ⟨.cons hadj' r', by simp [hr']⟩
        obtain ⟨q', hq'⟩ := hmap_ind p
        have hmk_ball : ∀ {u : Fin n} (hu : u = v) (q'' : G.Walk u (φ₀ x)),
            q''.length = T.dist o x → w ∈ ballVerts G v r := by
          rintro _ rfl q'' hq''
          exact ⟨q''.append (SimpleGraph.Walk.cons hadj .nil), by
            simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
              SimpleGraph.Walk.length_nil, hq'']
            omega⟩
        have hwball : w ∈ ballVerts G v r := hmk_ball hφ₀o q' (hq'.trans hp)
        rw [← hrange₀] at hwball
        exact hw hwball
    symm
    refine Finset.card_bij
      (fun (σ : Equiv.Perm V) (_ : σ ∈ rootedAutFinset T o) =>
        (⟨fun x => φ₀ (σ x), φ₀.injective.comp σ.injective⟩ : V ↪ Fin n))
      ?_ ?_ ?_
    · intro σ hσ
      have hσ' := hσ
      simp only [rootedAutFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hσ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by simp [hσ'.1, hφ₀o], ?_⟩
      rw [good_iff_graph]
      have ⟨hadj₀, hext₀⟩ := (good_iff_graph T o r e φ₀).mp hgood₀
      refine ⟨fun x y => ?_, fun x hx w hw => ?_⟩
      · simp only [Function.Embedding.coeFn_mk]
        rw [hadj₀, hσ'.2]
      · simp only [Function.Embedding.coeFn_mk]
        have hdist : T.dist o (σ x) < r := by rw [dist_aut_eq T o hTree hσ]; exact hx
        have hw' : w ∉ Set.range φ₀ := by
          rintro ⟨y, rfl⟩
          exact hw ⟨σ.symm y, by simp⟩
        exact hext₀ (σ x) hdist w hw'
    · intro σ1 _ σ2 _ h
      ext x
      have h' : φ₀ (σ1 x) = φ₀ (σ2 x) := DFunLike.congr_fun h x
      exact φ₀.injective h'
    · intro φ hφ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
      rcases hφ with ⟨hφo, hgood⟩
      have hrange : Set.range φ = Set.range φ₀ := by
        rw [hrange₀, ← hφo, ballVerts_eq_range_of_good T o r hTree hgen hgood]
      have hex : ∀ x : V, ∃ y : V, φ₀ y = φ x := by
        intro x
        have : φ x ∈ Set.range φ₀ := by rw [← hrange]; exact ⟨x, rfl⟩
        exact this
      have hex' : ∀ y : V, ∃ x : V, φ x = φ₀ y := by
        intro y
        have : φ₀ y ∈ Set.range φ := by rw [hrange]; exact ⟨y, rfl⟩
        exact this
      let σ : Equiv.Perm V :=
        { toFun := fun x => Classical.choose (hex x)
          invFun := fun y => Classical.choose (hex' y)
          left_inv := fun x => by
            apply φ.injective
            rw [Classical.choose_spec (hex' _), Classical.choose_spec (hex x)]
          right_inv := fun y => by
            apply φ₀.injective
            rw [Classical.choose_spec (hex _), Classical.choose_spec (hex' y)] }
      have hσ_spec : ∀ x, φ₀ (σ x) = φ x := fun x => Classical.choose_spec (hex x)
      refine ⟨σ, ?_, ?_⟩
      · simp only [rootedAutFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨φ₀.injective (by rw [hσ_spec, hφo, hφ₀o]), fun x y => ?_⟩
        have ⟨hadj₀, _⟩ := (good_iff_graph T o r e φ₀).mp hgood₀
        have ⟨hadj, _⟩ := (good_iff_graph T o r e φ).mp hgood
        rw [← hadj₀, hσ_spec, hσ_spec, hadj]
      · exact DFunLike.ext _ _ hσ_spec
  · rw [if_neg hiso, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro φ _ hφ
    rcases hφ with ⟨hφo, hgood⟩
    apply hiso
    have hrange := ballVerts_eq_range_of_good T o r hTree hgen hgood
    rw [hφo] at hrange
    have hbij : Function.Bijective (fun x : V =>
        (⟨φ x, by rw [hrange]; exact ⟨x, rfl⟩⟩ : ballVerts G v r)) := by
      refine ⟨fun x y h => φ.injective (congrArg Subtype.val h), fun ⟨w, hw⟩ => ?_⟩
      rw [hrange] at hw
      rcases hw with ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    let eqv : V ≃ ballVerts G v r := Equiv.ofBijective _ hbij
    have hadj := ((good_iff_graph T o r e φ).mp hgood).1
    let iso : T ≃g G.induce (ballVerts G v r) :=
      { toEquiv := eqv
        map_rel_iff' := fun {x y} => by simpa [eqv] using hadj x y }
    refine ⟨iso.symm, ?_⟩
    apply iso.injective
    simp only [RelIso.apply_symm_apply]
    exact Subtype.ext hφo.symm

private lemma empiricalCount_eq_sum_good {n : ℕ} (hTree : T.IsTree)
    (hgen : ∀ x : V, T.dist o x ≤ r) (e : Edge n → Bool) :
    empiricalCount (graphOfEdges e) r T o =
      (1 / ((n : ℝ) * ((rootedAutFinset T o).card : ℝ))) *
        ∑ φ : V ↪ Fin n, if Good T o r e φ then (1 : ℝ) else 0 := by
  have hApos : (0 : ℝ) < ((rootedAutFinset T o).card : ℝ) :=
    Nat.cast_pos.mpr (rootedAutFinset_card_pos T o)
  have hfib : (∑ φ : V ↪ Fin n, if Good T o r e φ then (1 : ℝ) else 0) =
      ∑ v : Fin n, ∑ φ ∈ Finset.univ.filter (fun φ : V ↪ Fin n => φ o = v),
        if Good T o r e φ then (1 : ℝ) else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun φ : V ↪ Fin n => φ o)
      (fun _ _ => Finset.mem_univ _)]
  have hinner : ∀ v : Fin n,
      (∑ φ ∈ Finset.univ.filter (fun φ : V ↪ Fin n => φ o = v),
        if Good T o r e φ then (1 : ℝ) else 0) =
      ((rootedAutFinset T o).card : ℝ) *
        (if IsRootedBallIso (graphOfEdges e) v r T o then (1 : ℝ) else 0) := by
    intro v
    rw [Finset.sum_boole, Finset.filter_filter]
    have hc := card_good_at_vertex T o r hTree hgen e v
    rw [hc]
    split_ifs <;> simp
  rw [hfib]
  simp_rw [hinner]
  rw [← Finset.mul_sum, empiricalCount]
  by_cases hn : n = 0
  · subst hn; simp
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    calc
      (1 / (n : ℝ)) * _
          = (1 / (n : ℝ)) *
              ∑ v : Fin n, if IsRootedBallIso (graphOfEdges e) v r T o then (1 : ℝ) else 0 :=
            congrArg _ (Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl)
      _ = (1 / ((n : ℝ) * ((rootedAutFinset T o).card : ℝ))) *
            (((rootedAutFinset T o).card : ℝ) *
              ∑ v : Fin n, if IsRootedBallIso (graphOfEdges e) v r T o then (1 : ℝ) else 0) := by
            field_simp [hApos.ne', hn0]

/-! ## Section 4: Cylinder probabilities and `EdgeBlock` factorization -/

private lemma measurableSet_cylinder {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (ε : Edge n → Ω → Bool) (hmeas : ∀ ed, Measurable (ε ed))
    (P A : Finset (Edge n)) :
    MeasurableSet {ω | (∀ ed ∈ P, ε ed ω = true) ∧ (∀ ed ∈ A, ε ed ω = false)} := by
  have heq : {ω | (∀ ed ∈ P, ε ed ω = true) ∧ (∀ ed ∈ A, ε ed ω = false)} =
      (⋂ ed ∈ P, ε ed ⁻¹' {true}) ∩ (⋂ ed ∈ A, ε ed ⁻¹' {false}) := by
    ext ω; simp
  rw [heq]
  exact (Finset.measurableSet_biInter P fun ed _ => hmeas ed (MeasurableSet.of_discrete)).inter
    (Finset.measurableSet_biInter A fun ed _ => hmeas ed (MeasurableSet.of_discrete))

private lemma meas_cylinder {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ε : Edge n → Ω → Bool) (hmeas : ∀ ed, Measurable (ε ed))
    (hindep : iIndepFun ε μ)
    (hbern : ∀ ed, μ {ω | ε ed ω = true} = ENNReal.ofReal p)
    (P A : Finset (Edge n)) (hdisj : Disjoint P A) :
    μ.real {ω | (∀ ed ∈ P, ε ed ω = true) ∧ (∀ ed ∈ A, ε ed ω = false)} =
      p ^ P.card * (1 - p) ^ A.card := by
  have hfalse : ∀ ed, μ {ω | ε ed ω = false} = ENNReal.ofReal (1 - p) := by
    intro ed
    have hcompl : {ω | ε ed ω = false} = ({ω | ε ed ω = true})ᶜ := by
      ext ω; cases ε ed ω <;> simp
    have hpre : ε ed ⁻¹' ({true} : Set Bool) = {ω | ε ed ω = true} := by ext ω; simp
    have hmeas_t : MeasurableSet {ω | ε ed ω = true} := by
      rw [← hpre]; exact hmeas ed MeasurableSet.of_discrete
    rw [hcompl, measure_compl hmeas_t (measure_ne_top μ _),
      measure_univ, hbern ed, ENNReal.ofReal_sub 1 hp0, ENNReal.ofReal_one]
  let s : Edge n → Set Ω := fun ed =>
    if ed ∈ P then {ω | ε ed ω = true} else {ω | ε ed ω = false}
  have hset : {ω | (∀ ed ∈ P, ε ed ω = true) ∧ (∀ ed ∈ A, ε ed ω = false)} =
      ⋂ ed ∈ P ∪ A, s ed := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_union]
    constructor
    · rintro ⟨hP, hA⟩ ed (hed | hed)
      · simp [s, hed, hP ed hed]
      · have hnotP : ed ∉ P := Finset.disjoint_right.mp hdisj hed
        simp [s, hnotP, hA ed hed]
    · intro h
      refine ⟨fun ed hed => ?_, fun ed hed => ?_⟩
      · have := h ed (Or.inl hed); simpa [s, hed] using this
      · have hnotP : ed ∉ P := Finset.disjoint_right.mp hdisj hed
        have := h ed (Or.inr hed); simpa [s, hnotP] using this
  have hms : ∀ ed ∈ P ∪ A, MeasurableSet[(inferInstance : MeasurableSpace Bool).comap (ε ed)] (s ed) := by
    intro ed _
    by_cases hed : ed ∈ P
    · exact ⟨{true}, MeasurableSet.of_discrete, by ext ω; simp [s, hed]⟩
    · exact ⟨{false}, MeasurableSet.of_discrete, by ext ω; simp [s, hed]⟩
  have hμ : μ {ω | (∀ ed ∈ P, ε ed ω = true) ∧ (∀ ed ∈ A, ε ed ω = false)} =
      ENNReal.ofReal (p ^ P.card * (1 - p) ^ A.card) := by
    rw [hset, hindep.meas_biInter hms, Finset.prod_union hdisj]
    have hPprod : ∏ ed ∈ P, μ (s ed) = (ENNReal.ofReal p) ^ P.card := by
      rw [Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal p)
        (fun ed hed => by simp [s, hed, hbern ed]), Finset.prod_const]
    have hAprod : ∏ ed ∈ A, μ (s ed) = (ENNReal.ofReal (1 - p)) ^ A.card := by
      rw [Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal (1 - p)) (fun ed hed => by
        have hnotP : ed ∉ P := Finset.disjoint_right.mp hdisj hed
        simp [s, hnotP, hfalse ed]), Finset.prod_const]
    rw [hPprod, hAprod, ← ENNReal.ofReal_pow hp0, ← ENNReal.ofReal_pow (by linarith),
      ← ENNReal.ofReal_mul (pow_nonneg hp0 _)]
  rw [measureReal_def, hμ, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _))]

private structure EdgeBlock {n : ℕ} (U I : Finset (Fin n)) (P A : Finset (Edge n)) : Prop where
  sub : I ⊆ U
  present_in : ∀ ed ∈ P, ∀ w ∈ ed.1, w ∈ U
  absent_touches : ∀ ed ∈ A, ∃ w ∈ ed.1, w ∈ U
  absent_cross : ∀ u ∈ U, ∀ w : Fin n, w ∉ U →
    ∀ hne : u ≠ w, (⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Edge n) ∈ A ↔ u ∈ I

private lemma edgeBlock_of_emb {n : ℕ} (φ : V ↪ Fin n) :
    EdgeBlock (rangeFinset φ) (interiorImage T o r φ) (presentEdges T φ) (absentEdges T o r φ) where
  sub := by
    intro u hu
    simp only [interiorImage, Finset.mem_image] at hu
    rcases hu with ⟨x, _, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  present_in := by
    intro ed hed w hw
    rw [mem_presentEdges_iff] at hed
    rcases hed with ⟨x, y, _, heq⟩
    rw [← heq, Sym2.mem_iff] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  absent_touches := by
    intro ed hed
    rw [mem_absentEdges_iff] at hed
    rcases hed with ⟨x, y, _, _, heq⟩ | ⟨x, _, w, _, heq⟩
    · exact ⟨φ x, by rw [← heq]; exact Sym2.mem_mk_left _ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · exact ⟨φ x, by rw [← heq]; exact Sym2.mem_mk_left _ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  absent_cross := by
    intro u hu w hw hne
    rw [mem_absentEdges_iff]
    rw [mem_rangeFinset_iff] at hu hw
    rcases hu with ⟨x, rfl⟩
    constructor
    · rintro (⟨x', y', _, _, heq⟩ | ⟨x', hx', w', hw', heq⟩)
      · have hwmem : w ∈ s(φ x', φ y') := by rw [heq]; exact Sym2.mem_mk_right _ _
        simp only [Sym2.mem_iff] at hwmem
        rcases hwmem with rfl | rfl
        · exact False.elim (hw ⟨x', rfl⟩)
        · exact False.elim (hw ⟨y', rfl⟩)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hx : x' = x := φ.injective h1
          subst hx
          exact Finset.mem_image_of_mem _ (by simpa [interior] using hx')
        · exact False.elim (hw ⟨x', h1⟩)
    · intro hI
      simp only [interiorImage, Finset.mem_image] at hI
      rcases hI with ⟨x', hx', hxx'⟩
      have hx : x' = x := φ.injective hxx'
      subst hx
      exact Or.inr ⟨x', by simpa [interior] using hx', w, hw, rfl⟩

private lemma edgeBlock_union {n : ℕ} {U₁ I₁ U₂ I₂ : Finset (Fin n)}
    {P₁ A₁ P₂ A₂ : Finset (Edge n)}
    (h₁ : EdgeBlock U₁ I₁ P₁ A₁) (h₂ : EdgeBlock U₂ I₂ P₂ A₂) :
    EdgeBlock (U₁ ∪ U₂) (I₁ ∪ I₂) (P₁ ∪ P₂) (A₁ ∪ A₂) where
  sub := Finset.union_subset_union h₁.sub h₂.sub
  present_in := by
    intro ed hed w hw
    rw [Finset.mem_union] at hed ⊢
    rcases hed with h | h
    · exact Or.inl (h₁.present_in ed h w hw)
    · exact Or.inr (h₂.present_in ed h w hw)
  absent_touches := by
    intro ed hed
    rw [Finset.mem_union] at hed
    rcases hed with h | h
    · rcases h₁.absent_touches ed h with ⟨w, hw1, hw2⟩
      exact ⟨w, hw1, Finset.mem_union_left _ hw2⟩
    · rcases h₂.absent_touches ed h with ⟨w, hw1, hw2⟩
      exact ⟨w, hw1, Finset.mem_union_right _ hw2⟩
  absent_cross := by
    intro u hu w hw hne
    rw [Finset.mem_union] at hw
    push_neg at hw
    rcases hw with ⟨hw1, hw2⟩
    rw [Finset.mem_union, Finset.mem_union]
    constructor
    · rintro (hA1 | hA2)
      · have hu1 : u ∈ U₁ := by
          rcases h₁.absent_touches _ hA1 with ⟨z, hz1, hz2⟩
          simp only [Sym2.mem_iff] at hz1
          rcases hz1 with rfl | rfl
          · exact hz2
          · exact False.elim (hw1 hz2)
        exact Or.inl ((h₁.absent_cross u hu1 w hw1 hne).mp hA1)
      · have hu2 : u ∈ U₂ := by
          rcases h₂.absent_touches _ hA2 with ⟨z, hz1, hz2⟩
          simp only [Sym2.mem_iff] at hz1
          rcases hz1 with rfl | rfl
          · exact hz2
          · exact False.elim (hw2 hz2)
        exact Or.inr ((h₂.absent_cross u hu2 w hw2 hne).mp hA2)
    · rintro (hI1 | hI2)
      · exact Or.inl ((h₁.absent_cross u (h₁.sub hI1) w hw1 hne).mpr hI1)
      · exact Or.inr ((h₂.absent_cross u (h₂.sub hI2) w hw2 hne).mpr hI2)

private lemma edgeBlock_disjoint_factor {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (ε : Edge n → Ω → Bool) (hmeas : ∀ ed, Measurable (ε ed))
    (hindep : iIndepFun ε μ)
    (hbern : ∀ ed, μ {ω | ε ed ω = true} = ENNReal.ofReal p)
    {U₁ I₁ U₂ I₂ : Finset (Fin n)} {P₁ A₁ P₂ A₂ : Finset (Edge n)}
    (h₁ : EdgeBlock U₁ I₁ P₁ A₁) (h₂ : EdgeBlock U₂ I₂ P₂ A₂)
    (hU : Disjoint U₁ U₂) :
    μ.real {ω | ((∀ ed ∈ P₁, ε ed ω = true) ∧ (∀ ed ∈ A₁, ε ed ω = false)) ∧
                ((∀ ed ∈ P₂, ε ed ω = true) ∧ (∀ ed ∈ A₂, ε ed ω = false))} =
      μ.real {ω | (∀ ed ∈ P₁, ε ed ω = true) ∧ (∀ ed ∈ A₁, ε ed ω = false)} *
      μ.real {ω | (∀ ed ∈ P₂, ε ed ω = true) ∧ (∀ ed ∈ A₂, ε ed ω = false)} *
      ((1 - p)⁻¹) ^ (I₁.card * I₂.card) := by
  by_cases hd1 : Disjoint P₁ A₁
  · by_cases hd2 : Disjoint P₂ A₂
    · have hP12 : Disjoint P₁ P₂ := by
        rw [Finset.disjoint_left]
        intro ed h1p h2p
        rcases ed with ⟨e, hnd⟩
        induction e using Sym2.ind with
        | _ a b =>
          exact Finset.disjoint_left.mp hU
            (h₁.present_in _ h1p a (Sym2.mem_mk_left _ _))
            (h₂.present_in _ h2p a (Sym2.mem_mk_left _ _))
      have hP1A2 : Disjoint P₁ A₂ := by
        rw [Finset.disjoint_left]
        intro ed h1p h2a
        rcases h₂.absent_touches ed h2a with ⟨w, hw1, hw2⟩
        exact Finset.disjoint_left.mp hU (h₁.present_in ed h1p w hw1) hw2
      have hP2A1 : Disjoint P₂ A₁ := by
        rw [Finset.disjoint_left]
        intro ed h2p h1a
        rcases h₁.absent_touches ed h1a with ⟨w, hw1, hw2⟩
        exact Finset.disjoint_left.mp hU hw2 (h₂.present_in ed h2p w hw1)
      have hdU : Disjoint (P₁ ∪ P₂) (A₁ ∪ A₂) :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨hd1, hP1A2⟩,
           Finset.disjoint_union_right.mpr ⟨hP2A1, hd2⟩⟩
      have hAinter : (A₁ ∩ A₂).card = I₁.card * I₂.card := by
        rw [← Finset.card_product]
        symm
        refine Finset.card_bij
          (fun (x : Fin n × Fin n) (hx : x ∈ I₁ ×ˢ I₂) =>
            (⟨s(x.1, x.2), by
              rw [Finset.mem_product] at hx
              have hne : x.1 ≠ x.2 := fun h =>
                Finset.disjoint_left.mp hU (h₁.sub hx.1) (h ▸ h₂.sub hx.2)
              simpa using hne⟩ : Edge n))
          ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_product] at hx
          have hu1 : x.1 ∈ U₁ := h₁.sub hx.1
          have hu2 : x.2 ∈ U₂ := h₂.sub hx.2
          have h21 : x.1 ∉ U₂ := Finset.disjoint_left.mp hU hu1
          have hne : x.1 ≠ x.2 := fun h => h21 (h ▸ hu2)
          rw [Finset.mem_inter]
          refine ⟨(h₁.absent_cross x.1 hu1 x.2 (Finset.disjoint_right.mp hU hu2) hne).mpr hx.1, ?_⟩
          have hswap : (⟨s(x.1, x.2), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Edge n) =
              ⟨s(x.2, x.1), Sym2.mk_isDiag_iff.not.mpr hne.symm⟩ :=
            Subtype.ext Sym2.eq_swap
          rw [hswap]
          exact (h₂.absent_cross x.2 hu2 x.1 h21 hne.symm).mpr hx.2
        · intro x1 hx1 x2 hx2 h
          have hEq : s(x1.1, x1.2) = s(x2.1, x2.2) := congrArg Subtype.val h
          rw [Finset.mem_product] at hx1 hx2
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact Prod.ext h1' h2'
          · exact False.elim (Finset.disjoint_left.mp hU (h₁.sub hx1.1) (h1' ▸ h₂.sub hx2.2))
        · intro ed hed
          rw [Finset.mem_inter] at hed
          rcases h₁.absent_touches ed hed.1 with ⟨u, hu1, huU1⟩
          rcases h₂.absent_touches ed hed.2 with ⟨v, hv1, hvU2⟩
          have huv : u ≠ v := fun h => Finset.disjoint_left.mp hU huU1 (h ▸ hvU2)
          have heq : ed.1 = s(u, v) := by
            rcases ed with ⟨e, _⟩
            induction e using Sym2.ind with
            | _ a b =>
              simp only [Sym2.mem_iff] at hu1 hv1
              rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
              · exact False.elim (huv rfl)
              · rfl
              · exact Sym2.eq_swap
              · exact False.elim (huv rfl)
          have hed_eq : ed = ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ := Subtype.ext heq
          have hed_eq' : ed = ⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr huv.symm⟩ :=
            Subtype.ext (heq.trans Sym2.eq_swap)
          have huI1 : u ∈ I₁ :=
            (h₁.absent_cross u huU1 v (Finset.disjoint_right.mp hU hvU2) huv).mp (hed_eq ▸ hed.1)
          have hvI2 : v ∈ I₂ :=
            (h₂.absent_cross v hvU2 u (Finset.disjoint_left.mp hU huU1) huv.symm).mp (hed_eq' ▸ hed.2)
          exact ⟨(u, v), Finset.mem_product.mpr ⟨huI1, hvI2⟩, hed_eq.symm⟩
      have hset : {ω | ((∀ ed ∈ P₁, ε ed ω = true) ∧ (∀ ed ∈ A₁, ε ed ω = false)) ∧
                       ((∀ ed ∈ P₂, ε ed ω = true) ∧ (∀ ed ∈ A₂, ε ed ω = false))} =
          {ω | (∀ ed ∈ P₁ ∪ P₂, ε ed ω = true) ∧ (∀ ed ∈ A₁ ∪ A₂, ε ed ω = false)} := by
        ext ω
        simp only [Set.mem_setOf_eq, Finset.mem_union, or_imp, forall_and]
        tauto
      rw [hset,
        meas_cylinder μ hp0 hp1.le ε hmeas hindep hbern (P₁ ∪ P₂) (A₁ ∪ A₂) hdU,
        meas_cylinder μ hp0 hp1.le ε hmeas hindep hbern P₁ A₁ hd1,
        meas_cylinder μ hp0 hp1.le ε hmeas hindep hbern P₂ A₂ hd2,
        Finset.card_union_of_disjoint hP12]
      have hcardA : (A₁ ∪ A₂).card + I₁.card * I₂.card = A₁.card + A₂.card := by
        rw [← hAinter, Finset.card_union_add_card_inter]
      have h1p : (1 - p) ≠ 0 := by linarith
      have hpowA : (1 - p) ^ (A₁ ∪ A₂).card * (1 - p) ^ (I₁.card * I₂.card) =
          (1 - p) ^ A₁.card * (1 - p) ^ A₂.card := by
        rw [← pow_add, hcardA, pow_add]
      have hpow_ne : (1 - p) ^ (I₁.card * I₂.card) ≠ 0 := pow_ne_zero _ h1p
      apply mul_right_cancel₀ hpow_ne
      calc
        p ^ (P₁.card + P₂.card) * (1 - p) ^ (A₁ ∪ A₂).card * (1 - p) ^ (I₁.card * I₂.card)
            = p ^ P₁.card * p ^ P₂.card * ((1 - p) ^ (A₁ ∪ A₂).card * (1 - p) ^ (I₁.card * I₂.card)) := by
              rw [pow_add]; ring
        _ = p ^ P₁.card * p ^ P₂.card * ((1 - p) ^ A₁.card * (1 - p) ^ A₂.card) := by rw [hpowA]
        _ = p ^ P₁.card * (1 - p) ^ A₁.card * (p ^ P₂.card * (1 - p) ^ A₂.card) * 1 := by ring
        _ = p ^ P₁.card * (1 - p) ^ A₁.card * (p ^ P₂.card * (1 - p) ^ A₂.card) *
              (((1 - p) ^ (I₁.card * I₂.card))⁻¹ * (1 - p) ^ (I₁.card * I₂.card)) := by
              rw [inv_mul_cancel₀ hpow_ne]
        _ = p ^ P₁.card * (1 - p) ^ A₁.card * (p ^ P₂.card * (1 - p) ^ A₂.card) *
              ((1 - p)⁻¹) ^ (I₁.card * I₂.card) * (1 - p) ^ (I₁.card * I₂.card) := by
              rw [inv_pow]; ring
    · have hempty2 : {ω | (∀ ed ∈ P₂, ε ed ω = true) ∧ (∀ ed ∈ A₂, ε ed ω = false)} = ∅ := by
        rw [Finset.not_disjoint_iff] at hd2
        rcases hd2 with ⟨ed, hp, ha⟩
        ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hP, hA⟩
        have h1 := hP ed hp; have h2 := hA ed ha
        rw [h1] at h2; exact Bool.noConfusion h2
      have hempty12 : {ω | ((∀ ed ∈ P₁, ε ed ω = true) ∧ (∀ ed ∈ A₁, ε ed ω = false)) ∧
                           ((∀ ed ∈ P₂, ε ed ω = true) ∧ (∀ ed ∈ A₂, ε ed ω = false))} = ∅ := by
        ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, h2⟩
        have : ω ∈ (∅ : Set Ω) := hempty2 ▸ h2
        exact this
      rw [hempty2, hempty12]
      simp
  · have hempty1 : {ω | (∀ ed ∈ P₁, ε ed ω = true) ∧ (∀ ed ∈ A₁, ε ed ω = false)} = ∅ := by
      rw [Finset.not_disjoint_iff] at hd1
      rcases hd1 with ⟨ed, hp, ha⟩
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hP, hA⟩
      have h1 := hP ed hp; have h2 := hA ed ha
      rw [h1] at h2; exact Bool.noConfusion h2
    have hempty12 : {ω | ((∀ ed ∈ P₁, ε ed ω = true) ∧ (∀ ed ∈ A₁, ε ed ω = false)) ∧
                         ((∀ ed ∈ P₂, ε ed ω = true) ∧ (∀ ed ∈ A₂, ε ed ω = false))} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, _⟩
      have : ω ∈ (∅ : Set Ω) := hempty1 ▸ h1
      exact this
    rw [hempty1, hempty12]
    simp

/-! ## Section 5: Combinatorics of tuples and potential inequality -/

private def overlapGraph {n : ℕ} {m : ℕ} (S : Fin m → Finset (Fin n)) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ ¬ Disjoint (S i) (S j)
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

private lemma card_tuples_union_eq {n : ℕ} (r_cnt : ℕ) (m : ℕ) :
    (Finset.univ.filter (fun φ : Fin r_cnt → (V ↪ Fin n) =>
      (Finset.univ.biUnion (fun i => rangeFinset (φ i))).card = m)).card ≤
      (r_cnt * Fintype.card V) ^ (r_cnt * Fintype.card V) * n ^ m := by
  by_cases hm : m ≤ r_cnt * Fintype.card V
  · set S_all := Finset.univ.filter (fun φ : Fin r_cnt → (V ↪ Fin n) =>
      (Finset.univ.biUnion (fun i => rangeFinset (φ i))).card = m)
    have hfib : S_all.card =
        ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          (S_all.filter (fun φ => Finset.univ.biUnion (fun i => rangeFinset (φ i)) = U)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext φ
        simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_filter, S_all, Finset.mem_univ]
        constructor
        · intro h; exact ⟨Finset.univ.biUnion (fun i => rangeFinset (φ i)), h, h, rfl⟩
        · rintro ⟨_, _, h, _⟩; exact h
      · intro U1 _ U2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro φ h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [hfib]
    have hperU : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        (S_all.filter (fun φ => Finset.univ.biUnion (fun i => rangeFinset (φ i)) = U)).card ≤
          (r_cnt * Fintype.card V) ^ (r_cnt * Fintype.card V) := by
      intro U hU
      have hUcard : U.card = m := (Finset.mem_powersetCard.mp hU).2
      let T_U := S_all.filter (fun φ => Finset.univ.biUnion (fun i => rangeFinset (φ i)) = U)
      let f : T_U → (Fin r_cnt → V → U) := fun ⟨φ, hφ⟩ i x =>
        ⟨φ i x, by
          have hEq := (Finset.mem_filter.mp hφ).2
          rw [← hEq, Finset.mem_biUnion]
          exact ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
      have hinj : Function.Injective f := by
        intro ⟨φ1, h1⟩ ⟨φ2, h2⟩ hEq
        exact Subtype.ext (funext fun i => DFunLike.ext _ _ fun x =>
          congrArg Subtype.val (congrFun (congrFun hEq i) x))
      have hcard := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_coe, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] at hcard
      calc
        T_U.card ≤ (U.card ^ Fintype.card V) ^ r_cnt := hcard
        _ = m ^ (r_cnt * Fintype.card V) := by rw [hUcard, ← pow_mul, mul_comm (Fintype.card V) r_cnt]
        _ ≤ (r_cnt * Fintype.card V) ^ (r_cnt * Fintype.card V) := Nat.pow_le_pow_left hm _
    calc
      ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          (S_all.filter (fun φ => Finset.univ.biUnion (fun i => rangeFinset (φ i)) = U)).card
        ≤ ∑ _U ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            (r_cnt * Fintype.card V) ^ (r_cnt * Fintype.card V) := Finset.sum_le_sum hperU
      _ = ((Finset.univ : Finset (Fin n)).powersetCard m).card *
            (r_cnt * Fintype.card V) ^ (r_cnt * Fintype.card V) := by rw [Finset.sum_const, smul_eq_mul]
      _ = n.choose m * (r_cnt * Fintype.card V) ^ (r_cnt * Fintype.card V) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ ≤ n ^ m * (r_cnt * Fintype.card V) ^ (r_cnt * Fintype.card V) :=
          Nat.mul_le_mul_right _ (choose_le_pow n m)
      _ = (r_cnt * Fintype.card V) ^ (r_cnt * Fintype.card V) * n ^ m := mul_comm _ _
  · have hempty : Finset.univ.filter (fun φ : Fin r_cnt → (V ↪ Fin n) =>
        (Finset.univ.biUnion (fun i => rangeFinset (φ i))).card = m) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro φ _ heq
      have hle : (Finset.univ.biUnion (fun i => rangeFinset (φ i))).card ≤
          r_cnt * Fintype.card V := by
        calc
          (Finset.univ.biUnion (fun i => rangeFinset (φ i))).card
              ≤ ∑ i : Fin r_cnt, (rangeFinset (φ i)).card := Finset.card_biUnion_le
          _ = ∑ _i : Fin r_cnt, Fintype.card V := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [rangeFinset, Finset.card_image_of_injective _ (φ i).injective, Finset.card_univ]
          _ = r_cnt * Fintype.card V := by simp
      omega
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

private lemma potential_step {n : ℕ} {m k : ℕ} (hk : 1 ≤ k)
    (S : Fin m → Finset (Fin n)) (hS : ∀ i, (S i).card = k)
    (K : Finset (Fin m)) (x : Fin m) (hx : x ∉ K) :
    ((insert x K).biUnion S).card +
      Fintype.card ((overlapGraph S).induce (K : Set (Fin m))).ConnectedComponent ≤
    (K.biUnion S).card + (k - 1) +
      Fintype.card ((overlapGraph S).induce (insert x K : Set (Fin m))).ConnectedComponent := by
  set G := overlapGraph S
  set GK := G.induce (K : Set (Fin m))
  set GK' := G.induce (insert x K : Set (Fin m))
  let incl : GK →g GK' :=
    { toFun := fun ⟨y, hy⟩ => ⟨y, Set.mem_insert_of_mem x hy⟩
      map_rel' := fun h => h }
  let f : GK.ConnectedComponent → GK'.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map incl
  let x' : ↥(insert x K : Set (Fin m)) := ⟨x, Set.mem_insert x (K : Set (Fin m))⟩
  let cx : GK'.ConnectedComponent := GK'.connectedComponentMk x'
  let D : Finset GK.ConnectedComponent := Finset.univ.filter (fun C => f C = cx)
  -- Helper: any walk in GK' from ⟨u, hu⟩ to x' must visit some y ∈ K adjacent to x
  -- with u reachable to y in GK
  have hhit : ∀ {a b : ↥(insert x K : Set (Fin m))} (p : GK'.Walk a b),
      b = x' → ∀ (ha : a.1 ∈ K),
      ∃ y : ↥(K : Set (Fin m)), GK.Reachable ⟨a.1, ha⟩ y ∧ G.Adj y.1 x := by
    intro a b p
    induction p with
    | nil =>
      intro hb ha
      rw [hb] at ha
      exact False.elim (hx ha)
    | @cons u v _ huv q ih =>
      intro hb hu
      by_cases hv : v.1 = x
      · have huv' : G.Adj u.1 v.1 := huv
        rw [hv] at huv'
        exact ⟨⟨u.1, hu⟩, SimpleGraph.Reachable.rfl, huv'⟩
      · have hvK : v.1 ∈ K := by
          have hv' : v.1 ∈ insert x (K : Set (Fin m)) := v.2
          rw [Set.mem_insert_iff] at hv'
          exact hv'.resolve_left hv
        rcases ih hb hvK with ⟨y, hy, hyx⟩
        have hGKu : GK.Adj ⟨u.1, hu⟩ ⟨v.1, hvK⟩ := huv
        exact ⟨y, hGKu.reachable.trans hy, hyx⟩
  -- Part 1: D.card ≤ (S x ∩ K.biUnion S).card
  have hD_le : D.card ≤ (S x ∩ K.biUnion S).card := by
    have hex : ∀ C ∈ D, ∃ y : ↥(K : Set (Fin m)), GK.connectedComponentMk y = C ∧
        ∃ w : Fin n, w ∈ S x ∩ S y.1 := by
      intro C hC
      obtain ⟨a, rfl⟩ := Quot.exists_rep C
      have hfC : f (GK.connectedComponentMk a) = cx := (Finset.mem_filter.mp hC).2
      have hreach : GK'.Reachable (incl a) x' := SimpleGraph.ConnectedComponent.exact hfC
      rcases hreach with ⟨p⟩
      rcases hhit p rfl a.2 with ⟨y, hay, hyx⟩
      have hnd : ¬ Disjoint (S y.1) (S x) := hyx.2
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨w, hwy, hwx⟩
      exact ⟨y, (SimpleGraph.ConnectedComponent.sound hay).symm, w, Finset.mem_inter.mpr ⟨hwx, hwy⟩⟩
    let pickW : D → Fin n := fun C => Classical.choose (Classical.choose_spec (hex C.1 C.2)).2
    have hpick_mem : ∀ C : D, pickW C ∈ S x ∩ K.biUnion S := by
      intro C
      let y := Classical.choose (hex C.1 C.2)
      have hw := Classical.choose_spec (Classical.choose_spec (hex C.1 C.2)).2
      rw [Finset.mem_inter] at hw ⊢
      exact ⟨hw.1, Finset.mem_biUnion.mpr ⟨y.1, y.2, hw.2⟩⟩
    have hpick_inj : Function.Injective pickW := by
      intro C1 C2 hEq
      let y1 := Classical.choose (hex C1.1 C1.2)
      let y2 := Classical.choose (hex C2.1 C2.2)
      have hy1 : GK.connectedComponentMk y1 = C1.1 := (Classical.choose_spec (hex C1.1 C1.2)).1
      have hy2 : GK.connectedComponentMk y2 = C2.1 := (Classical.choose_spec (hex C2.1 C2.2)).1
      have hw1 := (Finset.mem_inter.mp (Classical.choose_spec (Classical.choose_spec (hex C1.1 C1.2)).2)).2
      have hw2 := (Finset.mem_inter.mp (Classical.choose_spec (Classical.choose_spec (hex C2.1 C2.2)).2)).2
      have hreach : GK.Reachable y1 y2 := by
        by_cases hyeq : y1 = y2
        · rw [hyeq]
        · have hne : y1.1 ≠ y2.1 := fun h => hyeq (Subtype.ext h)
          have hnd : ¬ Disjoint (S y1.1) (S y2.1) :=
            Finset.not_disjoint_iff.mpr ⟨pickW C1, hw1, hEq ▸ hw2⟩
          have hadj : GK.Adj y1 y2 := ⟨hne, hnd⟩
          exact SimpleGraph.Adj.reachable hadj
      exact Subtype.ext (by rw [← hy1, ← hy2]; exact SimpleGraph.ConnectedComponent.sound hreach)
    have hcard := Fintype.card_le_of_injective
      (fun C : D => (⟨pickW C, hpick_mem C⟩ : (S x ∩ K.biUnion S : Finset (Fin n))))
      (fun C1 C2 h => hpick_inj (congrArg Subtype.val h))
    simpa only [Fintype.card_coe] using hcard
  -- Part 2: Fintype.card GK.ConnectedComponent + 1 ≤ Fintype.card GK'.ConnectedComponent + D.card
  have hcc : Fintype.card GK.ConnectedComponent + 1 ≤
      Fintype.card GK'.ConnectedComponent + D.card := by
    have hwalkK : ∀ {a b : ↥(insert x K : Set (Fin m))} (p : GK'.Walk a b),
        (∀ z ∈ p.support, z.1 ≠ x) → ∀ (ha : a.1 ∈ K) (hb : b.1 ∈ K),
        GK.Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b p
      induction p with
      | nil =>
        intro _ ha hb
        exact SimpleGraph.Reachable.rfl
      | @cons u v w huv q ih =>
        intro hno hu hw
        have hvne : v.1 ≠ x := hno v (by simp)
        have hvK : v.1 ∈ K := (Set.mem_insert_iff.mp v.2).resolve_left hvne
        have hno' : ∀ z ∈ q.support, z.1 ≠ x := fun z hz => hno z (by simp [hz])
        have hGKuv : GK.Adj ⟨u.1, hu⟩ ⟨v.1, hvK⟩ := huv
        exact hGKuv.reachable.trans (ih hno' hvK hw)
    have hinjOn : Set.InjOn f ((Finset.univ \ D : Finset _) : Set _) := by
      intro C1 hC1 C2 hC2 hEq
      have h1ne : f C1 ≠ cx := by
        rw [Finset.mem_coe, Finset.mem_sdiff] at hC1
        intro heq
        exact hC1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      obtain ⟨a, ha⟩ := Quot.exists_rep C1
      obtain ⟨b, hb⟩ := Quot.exists_rep C2
      have ha' : GK.connectedComponentMk a = C1 := ha
      have hb' : GK.connectedComponentMk b = C2 := hb
      rw [← ha'] at h1ne hEq ⊢
      rw [← hb'] at hEq ⊢
      have hreach : GK'.Reachable (incl a) (incl b) := SimpleGraph.ConnectedComponent.exact hEq
      rcases hreach with ⟨p⟩
      have hno : ∀ z ∈ p.support, z.1 ≠ x := by
        intro z hz hzx
        have hz' : z = x' := Subtype.ext hzx
        have hax : GK'.Reachable (incl a) x' := ⟨(p.takeUntil z hz).copy rfl hz'⟩
        exact h1ne (SimpleGraph.ConnectedComponent.sound hax)
      exact SimpleGraph.ConnectedComponent.sound (hwalkK p hno a.2 b.2)
    have hnotmem : cx ∉ (Finset.univ \ D).image f := by
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, D,
        Finset.mem_filter, not_exists, not_and]
      intro C hne hEq
      exact hne hEq
    have h1 : (Finset.univ \ D).card + 1 ≤ Fintype.card GK'.ConnectedComponent := by
      calc
        (Finset.univ \ D).card + 1
            = ((Finset.univ \ D).image f).card + 1 := by rw [Finset.card_image_of_injOn hinjOn]
        _ = (insert cx ((Finset.univ \ D).image f)).card :=
            (Finset.card_insert_of_notMem hnotmem).symm
        _ ≤ Finset.univ.card := Finset.card_le_univ _
        _ = Fintype.card GK'.ConnectedComponent := rfl
    have h2 : (Finset.univ \ D).card + D.card = Fintype.card GK.ConnectedComponent := by
      have hle := Finset.card_le_univ D
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    omega
  -- Part 3: Combine with union cardinality
  have hunion : ((insert x K).biUnion S).card + (S x ∩ K.biUnion S).card =
      k + (K.biUnion S).card := by
    rw [Finset.biUnion_insert, Finset.card_union_add_card_inter, hS x]
  change ((insert x K).biUnion S).card + Fintype.card GK.ConnectedComponent ≤
    (K.biUnion S).card + (k - 1) + Fintype.card GK'.ConnectedComponent
  omega

private lemma potential_bound {n : ℕ} {m k : ℕ} (hk : 1 ≤ k)
    (S : Fin m → Finset (Fin n)) (hS : ∀ i, (S i).card = k) (J : Finset (Fin m)) :
    (Finset.univ.biUnion S).card +
      Fintype.card ((overlapGraph S).induce (J : Set (Fin m))).ConnectedComponent ≤
    (J.biUnion S).card + (m - J.card) * (k - 1) +
      Fintype.card (overlapGraph S).ConnectedComponent := by
  have hmain : ∀ K : Finset (Fin m), J ⊆ K →
      (K.biUnion S).card +
        Fintype.card ((overlapGraph S).induce (J : Set (Fin m))).ConnectedComponent ≤
      (J.biUnion S).card + (K.card - J.card) * (k - 1) +
        Fintype.card ((overlapGraph S).induce (K : Set (Fin m))).ConnectedComponent := by
    intro K hJK
    obtain ⟨L, hdisj, rfl⟩ : ∃ L : Finset (Fin m), Disjoint J L ∧ J ∪ L = K :=
      ⟨K \ J, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hJK⟩
    induction L using Finset.induction_on with
    | empty => rw [Finset.union_empty]; simp
    | @insert x L hxL ih =>
      have hdisj' : Disjoint J L := Disjoint.mono_right (Finset.subset_insert x L) hdisj
      have hxJ : x ∉ J := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self x L)
      have hxJL : x ∉ J ∪ L := by simp [hxJ, hxL]
      have hstep := potential_step hk S hS (J ∪ L) x hxJL
      have hih := ih hdisj' (Finset.subset_union_left)
      have hEq : J ∪ insert x L = insert x (J ∪ L) := by
        ext y; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [hEq]
      have hcard1 : (insert x (J ∪ L)).card = (J ∪ L).card + 1 := Finset.card_insert_of_notMem hxJL
      have hJle : J.card ≤ (J ∪ L).card := Finset.card_le_card Finset.subset_union_left
      rw [hcard1]
      have hsub : (J ∪ L).card + 1 - J.card = ((J ∪ L).card - J.card) + 1 := by omega
      rw [hsub, add_mul, one_mul]
      have hstep' : ((insert x (J ∪ L)).biUnion S).card +
          Fintype.card ((overlapGraph S).induce ((J ∪ L : Finset (Fin m)) : Set (Fin m))).ConnectedComponent ≤
        ((J ∪ L).biUnion S).card + (k - 1) +
          Fintype.card ((overlapGraph S).induce ((insert x (J ∪ L) : Finset (Fin m)) : Set (Fin m))).ConnectedComponent := by
        have hiso : ((overlapGraph S).induce (insert x ((J ∪ L : Finset (Fin m)) : Set (Fin m)))) ≃g
            ((overlapGraph S).induce ((insert x (J ∪ L) : Finset (Fin m)) : Set (Fin m))) :=
          { toEquiv := Equiv.setCongr (Finset.coe_insert x (J ∪ L)).symm
            map_rel_iff' := Iff.rfl }
        have hcc_ins := Fintype.card_congr hiso.connectedComponentEquiv
        omega
      omega
  have h1 := hmain Finset.univ (Finset.subset_univ J)
  have heqv : ((overlapGraph S).induce ((Finset.univ : Finset (Fin m)) : Set (Fin m))) ≃g overlapGraph S :=
    { toEquiv := ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ i⟩, fun _ => rfl, fun _ => rfl⟩
      map_rel_iff' := Iff.rfl }
  have hcc_eq : Fintype.card ((overlapGraph S).induce ((Finset.univ : Finset (Fin m)) : Set (Fin m))).ConnectedComponent =
      Fintype.card (overlapGraph S).ConnectedComponent :=
    Fintype.card_congr heqv.connectedComponentEquiv
  have hcard_univ : (Finset.univ : Finset (Fin m)).card = m := by simp
  rw [hcard_univ, hcc_eq] at h1
  exact h1

private lemma edges_ge_verts_sub_cc {n : ℕ} {m : ℕ} (hTree : T.IsTree)
    (φ : Fin m → (V ↪ Fin n)) (J : Finset (Fin m)) :
    (J.biUnion (fun i => rangeFinset (φ i))).card ≤
      (J.biUnion (fun i => presentEdges T (φ i))).card +
      Fintype.card ((overlapGraph (fun i => rangeFinset (φ i))).induce (J : Set (Fin m))).ConnectedComponent := by
  set UJ := J.biUnion (fun i => rangeFinset (φ i))
  set EJ := J.biUnion (fun i => presentEdges T (φ i))
  set G_ov := (overlapGraph (fun i => rangeFinset (φ i))).induce (J : Set (Fin m))
  let HJ : SimpleGraph UJ :=
    { Adj := fun a b => ∃ i ∈ J, ∃ x y : V, T.Adj x y ∧ φ i x = a.1 ∧ φ i y = b.1
      symm := ⟨by
        rintro a b ⟨i, hi, x, y, hxy, ha, hb⟩
        exact ⟨i, hi, y, x, hxy.symm, hb, ha⟩⟩
      loopless := ⟨by
        rintro a ⟨i, _, x, y, hxy, ha, hb⟩
        exact hxy.ne ((φ i).injective (ha.trans hb.symm))⟩ }
  -- 1. HJ.edgeFinset.card ≤ EJ.card
  have hedge_le : HJ.edgeFinset.card ≤ EJ.card := by
    let f : {e : Sym2 UJ // e ∈ HJ.edgeFinset} → Edge n := fun ⟨e, he⟩ =>
      ⟨Sym2.map Subtype.val e, by
        induction e using Sym2.ind with
        | _ a b =>
          have hab : HJ.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he
          simpa [Sym2.map_pair_eq] using fun h => hab.ne (Subtype.ext h)⟩
    have hf_mem : ∀ e, f e ∈ EJ := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : HJ.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he
        rcases hab with ⟨i, hi, x, y, hxy, ha, hb⟩
        rw [Finset.mem_biUnion]
        refine ⟨i, hi, ?_⟩
        rw [mem_presentEdges_iff]
        exact ⟨x, y, hxy, by simp [f, Sym2.map_pair_eq, ha, hb]⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨e1, _⟩ ⟨e2, _⟩ hEq
      exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hEq))
    calc
      HJ.edgeFinset.card = Fintype.card {e : Sym2 UJ // e ∈ HJ.edgeFinset} := (Fintype.card_coe _).symm
      _ ≤ Fintype.card EJ := Fintype.card_le_of_injective
          (fun e => (⟨f e, hf_mem e⟩ : EJ))
          (fun e1 e2 h => hf_inj (congrArg Subtype.val h))
      _ = EJ.card := Fintype.card_coe _
  -- 2. Fintype.card HJ.ConnectedComponent ≤ Fintype.card G_ov.ConnectedComponent
  have hcc_le : Fintype.card HJ.ConnectedComponent ≤ Fintype.card G_ov.ConnectedComponent := by
    have hreach_in : ∀ (i : Fin m) (hi : i ∈ J) (x y : V),
        HJ.Reachable
          ⟨φ i x, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
          ⟨φ i y, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩ := by
      intro i hi x y
      rcases hTree.connected x y with ⟨p⟩
      induction p with
      | nil => exact SimpleGraph.Reachable.rfl
      | @cons a b c hab _ ih =>
        have hadj : HJ.Adj
            ⟨φ i a, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
            ⟨φ i b, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩ :=
          ⟨i, hi, a, b, hab, rfl, rfl⟩
        exact hadj.reachable.trans ih
    obtain ⟨v₀⟩ := hTree.connected.nonempty
    let rootOf : ↥(J : Set (Fin m)) → UJ := fun ⟨i, hi⟩ =>
      ⟨φ i v₀, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
    have hwd : ∀ (a b : ↥(J : Set (Fin m))), G_ov.Reachable a b →
        HJ.connectedComponentMk (rootOf a) = HJ.connectedComponentMk (rootOf b) := by
      rintro a b ⟨p⟩
      induction p with
      | nil => rfl
      | @cons i j l hij _ ih =>
        have hnd : ¬ Disjoint (rangeFinset (φ i.1)) (rangeFinset (φ j.1)) := hij.2
        rw [Finset.not_disjoint_iff] at hnd
        rcases hnd with ⟨w, hwi, hwj⟩
        simp only [rangeFinset, Finset.mem_image, Finset.mem_univ, true_and] at hwi hwj
        rcases hwi with ⟨x, rfl⟩
        rcases hwj with ⟨y, hyx⟩
        have hr1 := hreach_in i.1 i.2 v₀ x
        have hr2 := hreach_in j.1 j.2 y v₀
        have heq_sub : (⟨φ i.1 x, Finset.mem_biUnion.mpr ⟨i.1, i.2, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩ : UJ) =
            ⟨φ j.1 y, Finset.mem_biUnion.mpr ⟨j.1, j.2, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩ :=
          Subtype.ext hyx.symm
        rw [heq_sub] at hr1
        exact (SimpleGraph.ConnectedComponent.sound (hr1.trans hr2)).trans ih
    let g : G_ov.ConnectedComponent → HJ.ConnectedComponent :=
      Quot.lift (fun a => HJ.connectedComponentMk (rootOf a)) (fun a b h => hwd a b h)
    have hsurj : Function.Surjective g := by
      intro C
      obtain ⟨w, rfl⟩ := Quot.exists_rep C
      have hw := w.2
      rw [Finset.mem_biUnion] at hw
      rcases hw with ⟨i, hi, hwi⟩
      simp only [rangeFinset, Finset.mem_image, Finset.mem_univ, true_and] at hwi
      rcases hwi with ⟨x, hx⟩
      refine ⟨G_ov.connectedComponentMk ⟨i, hi⟩, ?_⟩
      change HJ.connectedComponentMk (rootOf ⟨i, hi⟩) = HJ.connectedComponentMk w
      have hr := hreach_in i hi v₀ x
      have hsub : (⟨φ i x, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩ : UJ) = w :=
        Subtype.ext hx
      rw [hsub] at hr
      exact SimpleGraph.ConnectedComponent.sound hr
    exact Fintype.card_le_of_surjective g hsurj
  have hmain := card_le_edgeFinset_add_cc HJ
  rw [Fintype.card_coe] at hmain
  change UJ.card ≤ EJ.card + Fintype.card G_ov.ConnectedComponent
  calc
    UJ.card ≤ HJ.edgeFinset.card + Fintype.card HJ.ConnectedComponent := by convert hmain
    _ ≤ EJ.card + Fintype.card G_ov.ConnectedComponent :=
      Nat.add_le_add (by convert hedge_le) (by convert hcc_le)

/-! ## Section 6: Classification of graphs on `Fin 4` by component count -/

private lemma cc_fin4_le (G : SimpleGraph (Fin 4)) :
    Fintype.card G.ConnectedComponent ≤ 4 := by
  simpa using Fintype.card_le_of_surjective G.connectedComponentMk
    Quot.exists_rep

private lemma cc_fin4_eq_four_iff (G : SimpleGraph (Fin 4))
    (h4 : Fintype.card G.ConnectedComponent = 4) :
    ∀ i j : Fin 4, ¬ G.Adj i j := by
  have hbij : Function.Bijective G.connectedComponentMk :=
    (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨Quot.exists_rep, by simp [h4]⟩
  intro i j hadj
  exact hadj.ne (hbij.1 (SimpleGraph.ConnectedComponent.sound hadj.reachable))

private lemma cc_fin4_eq_three (G : SimpleGraph (Fin 4))
    (h3 : Fintype.card G.ConnectedComponent = 3) :
    ∃ a b : Fin 4, a < b ∧ G.Adj a b ∧
      ∀ i j : Fin 4, i < j → G.Adj i j → i = a ∧ j = b := by
  have hex : ∃ a b : Fin 4, a < b ∧ G.Adj a b := by
    by_contra hno
    push_neg at hno
    have hbot : ∀ i j : Fin 4, ¬ G.Adj i j := by
      intro i j hadj
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hno i j hlt hadj
      · exact hadj.ne rfl
      · exact hno j i hgt hadj.symm
    have hinj : Function.Injective G.connectedComponentMk := by
      intro i j hEq
      rcases SimpleGraph.ConnectedComponent.exact hEq with ⟨p⟩
      cases p with
      | nil => rfl
      | cons hadj _ => exact False.elim (hbot _ _ hadj)
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hle
    omega
  rcases hex with ⟨a, b, hab, hadj⟩
  refine ⟨a, b, hab, hadj, fun i j hij hij_adj => ?_⟩
  by_contra hne
  have hneq_pair : (i ≠ a ∨ j ≠ b) := not_and_or.mp hne
  -- Two distinct edges in Fin 4 force at most 2 connected components
  have htwo : Fintype.card G.ConnectedComponent ≤ 2 := by
    have hmk_ab : G.connectedComponentMk a = G.connectedComponentMk b :=
      SimpleGraph.ConnectedComponent.sound hadj.reachable
    have hmk_ij : G.connectedComponentMk i = G.connectedComponentMk j :=
      SimpleGraph.ConnectedComponent.sound hij_adj.reachable
    -- Every vertex's component belongs to the image of (Finset.univ.erase b).erase j if b ≠ j, etc.
    have hcard_le : ∀ (s : Finset (Fin 4)), s.card ≤ 2 →
        (∀ x : Fin 4, ∃ y ∈ s, G.connectedComponentMk x = G.connectedComponentMk y) →
        Fintype.card G.ConnectedComponent ≤ 2 := by
      intro s hs hcov
      have hsub : (Finset.univ : Finset G.ConnectedComponent) ⊆ s.image G.connectedComponentMk := by
        intro C _
        obtain ⟨x, rfl⟩ := Quot.exists_rep C
        rcases hcov x with ⟨y, hy, hEq⟩
        exact Finset.mem_image.mpr ⟨y, hy, hEq.symm⟩
      calc
        Fintype.card G.ConnectedComponent = Finset.univ.card := rfl
        _ ≤ (s.image G.connectedComponentMk).card := Finset.card_le_card hsub
        _ ≤ s.card := Finset.card_image_le
        _ ≤ 2 := hs
    -- Case split over Fin 4 exhaustively: there are at most 2 vertices outside {b, j} (or {b, i})
    by_cases hbj : b ≠ j
    · refine hcard_le ((Finset.univ.erase b).erase j) ?_ ?_
      · have hb_mem : b ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ b
        have hj_mem : j ∈ (Finset.univ : Finset (Fin 4)).erase b :=
          Finset.mem_erase.mpr ⟨hbj.symm, Finset.mem_univ j⟩
        rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem hb_mem]
        decide
      · intro x
        by_cases hxb : x = b
        · subst hxb
          by_cases haj : a = j
          · refine ⟨i, ?_, by rw [← hmk_ab, haj, ← hmk_ij]⟩
            exact Finset.mem_erase.mpr ⟨hij.ne, Finset.mem_erase.mpr ⟨by omega, Finset.mem_univ i⟩⟩
          · refine ⟨a, ?_, hmk_ab.symm⟩
            exact Finset.mem_erase.mpr ⟨haj, Finset.mem_erase.mpr ⟨hab.ne, Finset.mem_univ a⟩⟩
        · by_cases hxj : x = j
          · subst hxj
            by_cases hib : i = b
            · refine ⟨a, ?_, by rw [← hmk_ij, hib, ← hmk_ab]⟩
              exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨hab.ne, Finset.mem_univ a⟩⟩
            · refine ⟨i, ?_, hmk_ij.symm⟩
              exact Finset.mem_erase.mpr ⟨hij.ne, Finset.mem_erase.mpr ⟨hib, Finset.mem_univ i⟩⟩
          · exact ⟨x, Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxb, Finset.mem_univ x⟩⟩, rfl⟩
    · push_neg at hbj
      subst hbj
      have hia : i ≠ a := hneq_pair.resolve_right (not_not.mpr rfl)
      refine hcard_le ((Finset.univ.erase a).erase i) ?_ ?_
      · have ha_mem : a ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ a
        have hi_mem : i ∈ (Finset.univ : Finset (Fin 4)).erase a :=
          Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩
        rw [Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem ha_mem]
        decide
      · intro x
        by_cases hxa : x = a
        · subst hxa
          refine ⟨b, ?_, hmk_ab⟩
          exact Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_erase.mpr ⟨hab.ne', Finset.mem_univ b⟩⟩
        · by_cases hxi : x = i
          · subst hxi
            refine ⟨b, ?_, hmk_ij⟩
            exact Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_erase.mpr ⟨hab.ne', Finset.mem_univ b⟩⟩
          · exact ⟨x, Finset.mem_erase.mpr ⟨hxi, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩⟩, rfl⟩
  omega

/-! ## Section 7: Fourth moment bound for fixed large `n` -/

private lemma integral_indicator_eq_measureReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    (∫ ω, (if ω ∈ s then (1 : ℝ) else 0) ∂μ) = μ.real s := by
  have hfn : (fun ω => if ω ∈ s then (1 : ℝ) else 0) = s.indicator (fun _ => (1 : ℝ)) := by
    ext ω; simp [Set.indicator]
  rw [hfn, integral_indicator_const _ hs, smul_eq_mul, mul_one]

private lemma integrable_indicator_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    Integrable (fun ω => if ω ∈ s then (1 : ℝ) else 0) μ := by
  have hfn : (fun ω => if ω ∈ s then (1 : ℝ) else 0) = s.indicator (fun _ => (1 : ℝ)) := by
    ext ω; simp [Set.indicator]
  rw [hfn]
  exact (integrable_const (1 : ℝ)).indicator hs

set_option maxHeartbeats 1600000 in
private lemma fourth_moment_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c)
    (hTree : T.IsTree) (hgen : ∀ x : V, T.dist o x ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (ε_n : Edge n → Ω → Bool),
        1 ≤ n → 2 * c ≤ (n : ℝ) →
        (∀ ed, Measurable (ε_n ed)) →
        iIndepFun ε_n μ →
        (∀ ed, μ {ω | ε_n ed ω = true} = ENNReal.ofReal (c / (n : ℝ))) →
        (∫ ω, (empiricalCount (graphOfEdges (fun ed => ε_n ed ω)) r T o -
               ∫ ω', empiricalCount (graphOfEdges (fun ed => ε_n ed ω')) r T o ∂μ) ^ 4 ∂μ) ≤
          C / (n : ℝ) ^ 2 := by
  set k := Fintype.card V
  set s := (interior T o r).card
  set eT := T.edgeFinset.card
  set A_card := (rootedAutFinset T o).card
  have hk1 : 1 ≤ k := by
    have : Nonempty V := ⟨o⟩
    exact Fintype.card_pos
  have heT : eT + 1 = k := hTree.card_edgeFinset
  set Cc : ℝ := max c 1
  have hCc1 : 1 ≤ Cc := le_max_right c 1
  have hc_le_Cc : c ≤ Cc := le_max_left c 1
  -- Construct an explicit uniform constant C independent of n
  set C0 : ℝ := ((2 : ℝ) ^ (s ^ 2 + 1)) ^ 2 * (6 * ((2 : ℝ) ^ (s ^ 2)) ^ 4) * Cc ^ (4 * k)
  set C1a : ℝ := (((2 : ℝ) ^ (2 * s ^ 2 + 1)) ^ 2 + ((2 : ℝ) ^ (2 * s ^ 2)) ^ 2 * (2 : ℝ) ^ (s ^ 2 + 1)) *
      (2 * k * ((2 * k : ℝ) ^ (2 * k)) * Cc ^ (4 * k))
  set C1b : ℝ := (2 * ((2 : ℝ) ^ (s ^ 2 + 1)) * (2 * ((2 : ℝ) ^ (s ^ 2)) ^ 2) + (2 : ℝ) ^ (s ^ 2 + 1)) *
      (2 * k * ((2 * k : ℝ) ^ (2 * k)) * Cc ^ (4 * k))
  set C2 : ℝ := 16 * ((4 * k + 1 : ℝ) * ((4 * k : ℝ) ^ (4 * k)) * Cc ^ (4 * k))
  refine ⟨C0 + 6 * (C1a + C1b) + C2, by positivity, ?_⟩
  intro n ε_n hn1 h2c hmeas hindep hbern
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set p : ℝ := c / (n : ℝ)
  have hp0 : 0 ≤ p := div_nonneg hc hn_pos.le
  have hp_half : p ≤ 1 / 2 := by
    rw [div_le_iff₀ hn_pos]; linarith
  have hp1 : p < 1 := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have h1p_le1 : 1 - p ≤ 1 := by linarith
  have hCc_pow : ∀ a : ℕ, a ≤ 4 * k → p ^ a ≤ Cc ^ (4 * k) / (n : ℝ) ^ a := by
    intro a ha
    rw [div_pow]
    gcongr
    calc
      c ^ a ≤ Cc ^ a := pow_le_pow_left₀ hc hc_le_Cc a
      _ ≤ Cc ^ (4 * k) := pow_le_pow_right₀ hCc1 ha
  -- Handle n < k trivially (no embeddings V ↪ Fin n)
  by_cases hnk : n < k
  · have hemp : IsEmpty (V ↪ Fin n) := ⟨fun φ => by
      have := Fintype.card_le_of_injective φ φ.injective
      simp only [Fintype.card_fin] at this
      omega⟩
    have hM0 : ∀ ω, empiricalCount (graphOfEdges (fun ed => ε_n ed ω)) r T o = 0 := by
      intro ω
      rw [empiricalCount_eq_sum_good T o r hTree hgen]
      simp
    simp only [hM0, integral_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    positivity
  push_neg at hnk
  -- Define goodSet and centered variable Y
  let goodSet : (V ↪ Fin n) → Set Ω := fun φ =>
    {ω | Good T o r (fun ed => ε_n ed ω) φ}
  have hgood_meas : ∀ φ, MeasurableSet (goodSet φ) := fun φ =>
    measurableSet_cylinder ε_n hmeas (presentEdges T φ) (absentEdges T o r φ)
  set q₁ : ℝ := p ^ eT * (1 - p) ^ ((nonEdgeFinset T).card + s * (n - k))
  have hq1_eq : ∀ φ : V ↪ Fin n, μ.real (goodSet φ) = q₁ := by
    intro φ
    have h := meas_cylinder μ hp0 hp1.le ε_n hmeas hindep hbern
      (presentEdges T φ) (absentEdges T o r φ) (disjoint_present_absent T o r φ)
    rw [card_presentEdges, card_absentEdges] at h
    exact h
  have hq1_nonneg : 0 ≤ q₁ := mul_nonneg (pow_nonneg hp0 _) (pow_nonneg h1p_pos.le _)
  have hq1_le : q₁ ≤ p ^ eT := by
    calc
      q₁ = p ^ eT * (1 - p) ^ ((nonEdgeFinset T).card + s * (n - k)) := rfl
      _ ≤ p ^ eT * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h1p_pos.le h1p_le1) (pow_nonneg hp0 _)
      _ = p ^ eT := mul_one _
  let ind : (V ↪ Fin n) → Ω → ℝ := fun φ ω => if ω ∈ goodSet φ then 1 else 0
  let Y : (V ↪ Fin n) → Ω → ℝ := fun φ ω => ind φ ω - q₁
  have hY_int : ∀ φ, Integrable (Y φ) μ := fun φ =>
    (integrable_indicator_one μ (hgood_meas φ)).sub (integrable_const q₁)
  have hY_prod_int : ∀ (φ : Fin 4 → (V ↪ Fin n)),
      Integrable (fun ω => ∏ i : Fin 4, Y (φ i) ω) μ := by
    intro φ
    have hmeas_prod : AEStronglyMeasurable (fun ω => ∏ i : Fin 4, Y (φ i) ω) μ := by
      convert Finset.aestronglyMeasurable_prod Finset.univ
        fun i _ => (hY_int (φ i)).aestronglyMeasurable using 1
      ext ω; simp [Finset.prod_apply]
    refine Integrable.of_bound hmeas_prod ((1 + q₁) ^ 4) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc
      ∏ i : Fin 4, |Y (φ i) ω| ≤ ∏ _i : Fin 4, (1 + q₁) := by
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
        have h1 : |ind (φ i) ω| ≤ 1 := by dsimp [ind]; split_ifs <;> norm_num
        calc
          |ind (φ i) ω - q₁| ≤ |ind (φ i) ω| + |q₁| := abs_sub _ _
          _ ≤ 1 + q₁ := by rw [abs_of_nonneg hq1_nonneg]; linarith
      _ = (1 + q₁) ^ 4 := by simp
  -- Rewrite M_n - E[M_n] = (1 / (n * A)) * ∑ φ, Y φ
  have hA_ge1 : (1 : ℝ) ≤ (A_card : ℝ) := by
    exact_mod_cast rootedAutFinset_card_pos T o
  have hM_centered : ∀ ω,
      empiricalCount (graphOfEdges (fun ed => ε_n ed ω)) r T o -
        ∫ ω', empiricalCount (graphOfEdges (fun ed => ε_n ed ω')) r T o ∂μ =
      (1 / ((n : ℝ) * (A_card : ℝ))) * ∑ φ : V ↪ Fin n, Y φ ω := by
    intro ω
    simp_rw [empiricalCount_eq_sum_good T o r hTree hgen]
    have hind_eq : ∀ (ω' : Ω) (φ : V ↪ Fin n),
        (if Good T o r (fun ed => ε_n ed ω') φ then (1 : ℝ) else 0) = ind φ ω' := by
      intro ω' φ
      by_cases h : Good T o r (fun ed => ε_n ed ω') φ
      · simp [ind, goodSet, h]
      · simp [ind, goodSet, h]
    simp_rw [hind_eq]
    rw [integral_const_mul, integral_finsetSum _ (fun φ _ => integrable_indicator_one μ (hgood_meas φ))]
    simp_rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun φ _ => ?_
    have hi := integral_indicator_eq_measureReal μ (hgood_meas φ)
    rw [hq1_eq φ] at hi
    dsimp only [Y]
    rw [hi]
  simp_rw [hM_centered]
  -- Expand 4th power into sum over Fin 4 → (V ↪ Fin n)
  have hexpand : ∀ ω, ((1 / ((n : ℝ) * (A_card : ℝ))) * ∑ φ : V ↪ Fin n, Y φ ω) ^ 4 =
      (1 / ((n : ℝ) * (A_card : ℝ))) ^ 4 *
        ∑ φ : Fin 4 → (V ↪ Fin n), ∏ i : Fin 4, Y (φ i) ω := by
    intro ω
    rw [mul_pow]
    congr 1
    have hpow : (∑ φ : V ↪ Fin n, Y φ ω) ^ 4 =
        ∏ _i : Fin 4, ∑ φ : V ↪ Fin n, Y φ ω := by simp
    rw [hpow, Fintype.prod_sum]
  simp_rw [hexpand]
  rw [integral_const_mul, integral_finsetSum _ (fun φ _ => hY_prod_int φ)]
  -- Since A_card ≥ 1, (1 / (n * A))^4 ≤ 1 / n^4
  have hscale : (1 / ((n : ℝ) * (A_card : ℝ))) ^ 4 ≤ 1 / (n : ℝ) ^ 4 := by
    rw [one_div, one_div, inv_pow]
    refine inv_anti₀ (pow_pos hn_pos 4) ?_
    exact pow_le_pow_left₀ hn_pos.le (by nlinarith) 4
  -- Partition Fin 4 → (V ↪ Fin n) into 3 buckets by connected component count
  let cc : (Fin 4 → (V ↪ Fin n)) → ℕ := fun φ =>
    Fintype.card (overlapGraph (fun i => rangeFinset (φ i))).ConnectedComponent
  let B0 := Finset.univ.filter (fun φ : Fin 4 → (V ↪ Fin n) => cc φ = 4)
  let B1 := Finset.univ.filter (fun φ : Fin 4 → (V ↪ Fin n) => cc φ = 3)
  let B2 := Finset.univ.filter (fun φ : Fin 4 → (V ↪ Fin n) => cc φ ≤ 2)
  have hpart : ∑ φ : Fin 4 → (V ↪ Fin n), ∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ =
      (∑ φ ∈ B0, ∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ) +
      (∑ φ ∈ B1, ∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ) +
      (∑ φ ∈ B2, ∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ) := by
    have hdisj01 : Disjoint B0 B1 := by
      rw [Finset.disjoint_left]; intro φ h0 h1
      simp only [B0, B1, Finset.mem_filter] at h0 h1; omega
    have hdisj012 : Disjoint (B0 ∪ B1) B2 := by
      rw [Finset.disjoint_left]; intro φ h01 h2
      simp only [B0, B1, B2, Finset.mem_union, Finset.mem_filter] at h01 h2
      rcases h01 with h0 | h1 <;> omega
    have huniv : B0 ∪ B1 ∪ B2 = Finset.univ := by
      ext φ
      simp only [B0, B1, B2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hle : cc φ ≤ 4 := cc_fin4_le (overlapGraph (fun i => rangeFinset (φ i)))
      omega
    rw [← Finset.sum_union hdisj01, ← Finset.sum_union hdisj012, huniv]
  -- Useful helper for integral of product of indicators on a subset J ⊆ Fin 4
  have hint_prod_ind : ∀ (φ : Fin 4 → (V ↪ Fin n)) (J : Finset (Fin 4)),
      (∫ ω, (∏ i ∈ J, ind (φ i) ω) ∂μ) = μ.real (⋂ i ∈ J, goodSet (φ i)) := by
    intro φ J
    have hfn : (fun ω => ∏ i ∈ J, ind (φ i) ω) =
        fun ω => if ω ∈ (⋂ i ∈ J, goodSet (φ i)) then (1 : ℝ) else 0 := by
      ext ω
      by_cases h : ω ∈ ⋂ i ∈ J, goodSet (φ i)
      · rw [if_pos h]
        simp only [Set.mem_iInter] at h
        exact Finset.prod_eq_one fun i hi => by simp [ind, h i hi]
      · rw [if_neg h]
        simp only [Set.mem_iInter, not_forall] at h
        rcases h with ⟨i, hi, hni⟩
        exact Finset.prod_eq_zero hi (by simp [ind, hni])
    rw [hfn]
    exact integral_indicator_eq_measureReal μ
      (Finset.measurableSet_biInter J fun i _ => hgood_meas (φ i))
  -- Helper: expanding ∏ i : Fin 4, Y (φ i) into 16 subsets
  have hexpand_Y : ∀ (φ : Fin 4 → (V ↪ Fin n)),
      (∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ) =
        ∑ J : Finset (Fin 4), (-q₁) ^ (4 - J.card) * μ.real (⋂ i ∈ J, goodSet (φ i)) := by
    intro φ
    have hpt : ∀ ω, (∏ i : Fin 4, Y (φ i) ω) =
        ∑ J : Finset (Fin 4), (-q₁) ^ (4 - J.card) * ∏ i ∈ J, ind (φ i) ω := by
      intro ω
      have h1 : ∀ i : Fin 4, Y (φ i) ω = ind (φ i) ω + (-q₁) := fun i => sub_eq_add_neg _ _
      simp_rw [h1]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, mul_comm]
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun J _ => ?_
      rw [integral_const_mul, hint_prod_ind]
    · intro J _
      have hfn : ∀ ω, (∏ i ∈ J, ind (φ i) ω) =
          if ω ∈ (⋂ i ∈ J, goodSet (φ i)) then (1 : ℝ) else 0 := by
        intro ω
        by_cases h : ω ∈ ⋂ i ∈ J, goodSet (φ i)
        · rw [if_pos h]; simp only [Set.mem_iInter] at h
          exact Finset.prod_eq_one fun i hi => by simp [ind, h i hi]
        · rw [if_neg h]; simp only [Set.mem_iInter, not_forall] at h
          rcases h with ⟨i, hi, hni⟩
          exact Finset.prod_eq_zero hi (by simp [ind, hni])
      simp_rw [hfn]
      exact (integrable_indicator_one μ
        (Finset.measurableSet_biInter J fun i _ => hgood_meas (φ i))).const_mul _
  -- Helper for disjoint goodSets
  set t : ℝ := ((1 - p)⁻¹) ^ (s ^ 2)
  have ht_bounds := inv_one_sub_pow_bounds hp0 hp_half (s ^ 2)
  have ht_ge1 : 1 ≤ t := ht_bounds.1
  have ht_le : t ≤ (2 : ℝ) ^ (s ^ 2) := ht_bounds.2.1
  have ht_sub : t - 1 ≤ (2 : ℝ) ^ (s ^ 2 + 1) * p := ht_bounds.2.2
  -- Helper: measure of intersection of m pairwise-disjoint goodSets
  have hdisj2 : ∀ (φ1 φ2 : V ↪ Fin n), Disjoint (rangeFinset φ1) (rangeFinset φ2) →
      μ.real (goodSet φ1 ∩ goodSet φ2) = q₁ ^ 2 * t := by
    intro φ1 φ2 hd
    have h := edgeBlock_disjoint_factor μ hp0 hp1 ε_n hmeas hindep hbern
      (edgeBlock_of_emb T o r φ1) (edgeBlock_of_emb T o r φ2) hd
    have hI1 : (interiorImage T o r φ1).card = s :=
      Finset.card_image_of_injective _ φ1.injective
    have hI2 : (interiorImage T o r φ2).card = s :=
      Finset.card_image_of_injective _ φ2.injective
    have hset : {ω | ((∀ ed ∈ presentEdges T φ1, ε_n ed ω = true) ∧
                      (∀ ed ∈ absentEdges T o r φ1, ε_n ed ω = false)) ∧
                     ((∀ ed ∈ presentEdges T φ2, ε_n ed ω = true) ∧
                      (∀ ed ∈ absentEdges T o r φ2, ε_n ed ω = false))} =
        goodSet φ1 ∩ goodSet φ2 := by ext ω; simp [goodSet, Good]
    rw [hset] at h
    rw [h, hI1, hI2]
    change μ.real (goodSet φ1) * μ.real (goodSet φ2) * ((1 - p)⁻¹) ^ (s * s) = q₁ ^ 2 * t
    rw [hq1_eq φ1, hq1_eq φ2, ← sq, ← sq]
  have hdisj3 : ∀ (φ1 φ2 φ3 : V ↪ Fin n),
      Disjoint (rangeFinset φ1) (rangeFinset φ2) →
      Disjoint (rangeFinset φ1) (rangeFinset φ3) →
      Disjoint (rangeFinset φ2) (rangeFinset φ3) →
      μ.real (goodSet φ1 ∩ goodSet φ2 ∩ goodSet φ3) = q₁ ^ 3 * t ^ 3 := by
    intro φ1 φ2 φ3 h12 h13 h23
    have hb12 := edgeBlock_union (edgeBlock_of_emb T o r φ1) (edgeBlock_of_emb T o r φ2)
    have h12_3 : Disjoint (rangeFinset φ1 ∪ rangeFinset φ2) (rangeFinset φ3) :=
      Finset.disjoint_union_left.mpr ⟨h13, h23⟩
    have h := edgeBlock_disjoint_factor μ hp0 hp1 ε_n hmeas hindep hbern
      hb12 (edgeBlock_of_emb T o r φ3) h12_3
    have hI12_disj : Disjoint (interiorImage T o r φ1) (interiorImage T o r φ2) :=
      Disjoint.mono (edgeBlock_of_emb T o r φ1).sub (edgeBlock_of_emb T o r φ2).sub h12
    have hI12 : (interiorImage T o r φ1 ∪ interiorImage T o r φ2).card = 2 * s := by
      rw [Finset.card_union_of_disjoint hI12_disj, interiorImage, interiorImage,
        Finset.card_image_of_injective _ φ1.injective,
        Finset.card_image_of_injective _ φ2.injective]
      dsimp only [s]; ring
    have hI3 : (interiorImage T o r φ3).card = s :=
      Finset.card_image_of_injective _ φ3.injective
    have hset12 : {ω | (∀ ed ∈ presentEdges T φ1 ∪ presentEdges T φ2, ε_n ed ω = true) ∧
                       (∀ ed ∈ absentEdges T o r φ1 ∪ absentEdges T o r φ2, ε_n ed ω = false)} =
        goodSet φ1 ∩ goodSet φ2 := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, goodSet, Good, Finset.mem_union, or_imp, forall_and]; tauto
    have hset123 : {ω | ((∀ ed ∈ presentEdges T φ1 ∪ presentEdges T φ2, ε_n ed ω = true) ∧
                         (∀ ed ∈ absentEdges T o r φ1 ∪ absentEdges T o r φ2, ε_n ed ω = false)) ∧
                        ((∀ ed ∈ presentEdges T φ3, ε_n ed ω = true) ∧
                         (∀ ed ∈ absentEdges T o r φ3, ε_n ed ω = false))} =
        goodSet φ1 ∩ goodSet φ2 ∩ goodSet φ3 := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, goodSet, Good, Finset.mem_union, or_imp, forall_and]; tauto
    rw [hset123, hset12] at h
    rw [h, hI12, hI3, hdisj2 φ1 φ2 h12]
    change (q₁ ^ 2 * t) * μ.real (goodSet φ3) * ((1 - p)⁻¹) ^ (2 * s * s) = q₁ ^ 3 * t ^ 3
    rw [hq1_eq φ3]
    have hpow : ((1 - p)⁻¹) ^ (2 * s * s) = t ^ 2 := by
      have : 2 * s * s = s ^ 2 * 2 := by ring
      rw [this, pow_mul]
    rw [hpow]; ring
  have hdisj4 : ∀ (φ1 φ2 φ3 φ4 : V ↪ Fin n),
      Disjoint (rangeFinset φ1) (rangeFinset φ2) →
      Disjoint (rangeFinset φ1) (rangeFinset φ3) →
      Disjoint (rangeFinset φ1) (rangeFinset φ4) →
      Disjoint (rangeFinset φ2) (rangeFinset φ3) →
      Disjoint (rangeFinset φ2) (rangeFinset φ4) →
      Disjoint (rangeFinset φ3) (rangeFinset φ4) →
      μ.real (goodSet φ1 ∩ goodSet φ2 ∩ goodSet φ3 ∩ goodSet φ4) = q₁ ^ 4 * t ^ 6 := by
    intro φ1 φ2 φ3 φ4 h12 h13 h14 h23 h24 h34
    have hb123 := edgeBlock_union
      (edgeBlock_union (edgeBlock_of_emb T o r φ1) (edgeBlock_of_emb T o r φ2))
      (edgeBlock_of_emb T o r φ3)
    have h123_4 : Disjoint ((rangeFinset φ1 ∪ rangeFinset φ2) ∪ rangeFinset φ3) (rangeFinset φ4) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩
    have h := edgeBlock_disjoint_factor μ hp0 hp1 ε_n hmeas hindep hbern
      hb123 (edgeBlock_of_emb T o r φ4) h123_4
    have hI12_d : Disjoint (interiorImage T o r φ1) (interiorImage T o r φ2) :=
      Disjoint.mono (edgeBlock_of_emb T o r φ1).sub (edgeBlock_of_emb T o r φ2).sub h12
    have hI123_d : Disjoint (interiorImage T o r φ1 ∪ interiorImage T o r φ2) (interiorImage T o r φ3) :=
      Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono (edgeBlock_of_emb T o r φ1).sub (edgeBlock_of_emb T o r φ3).sub h13,
         Disjoint.mono (edgeBlock_of_emb T o r φ2).sub (edgeBlock_of_emb T o r φ3).sub h23⟩
    have hI123 : ((interiorImage T o r φ1 ∪ interiorImage T o r φ2) ∪ interiorImage T o r φ3).card = 3 * s := by
      rw [Finset.card_union_of_disjoint hI123_d, Finset.card_union_of_disjoint hI12_d,
        interiorImage, interiorImage, interiorImage,
        Finset.card_image_of_injective _ φ1.injective,
        Finset.card_image_of_injective _ φ2.injective,
        Finset.card_image_of_injective _ φ3.injective]
      dsimp only [s]; ring
    have hI4 : (interiorImage T o r φ4).card = s :=
      Finset.card_image_of_injective _ φ4.injective
    have hset123 : {ω | (∀ ed ∈ (presentEdges T φ1 ∪ presentEdges T φ2) ∪ presentEdges T φ3, ε_n ed ω = true) ∧
                        (∀ ed ∈ (absentEdges T o r φ1 ∪ absentEdges T o r φ2) ∪ absentEdges T o r φ3, ε_n ed ω = false)} =
        goodSet φ1 ∩ goodSet φ2 ∩ goodSet φ3 := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, goodSet, Good, Finset.mem_union, or_imp, forall_and]; tauto
    have hset1234 : {ω | ((∀ ed ∈ (presentEdges T φ1 ∪ presentEdges T φ2) ∪ presentEdges T φ3, ε_n ed ω = true) ∧
                          (∀ ed ∈ (absentEdges T o r φ1 ∪ absentEdges T o r φ2) ∪ absentEdges T o r φ3, ε_n ed ω = false)) ∧
                         ((∀ ed ∈ presentEdges T φ4, ε_n ed ω = true) ∧
                          (∀ ed ∈ absentEdges T o r φ4, ε_n ed ω = false))} =
        goodSet φ1 ∩ goodSet φ2 ∩ goodSet φ3 ∩ goodSet φ4 := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, goodSet, Good, Finset.mem_union, or_imp, forall_and]; tauto
    rw [hset1234, hset123] at h
    rw [h, hI123, hI4, hdisj3 φ1 φ2 φ3 h12 h13 h23]
    change (q₁ ^ 3 * t ^ 3) * μ.real (goodSet φ4) * ((1 - p)⁻¹) ^ (3 * s * s) = q₁ ^ 4 * t ^ 6
    rw [hq1_eq φ4]
    have hpow : ((1 - p)⁻¹) ^ (3 * s * s) = t ^ 3 := by
      have : 3 * s * s = s ^ 2 * 3 := by ring
      rw [this, pow_mul]
    rw [hpow]; ring

  -- ===== BUCKET 0: Pairwise disjoint quadruples =====
  have hB0 : ∑ φ ∈ B0, ∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ ≤ C0 * (n : ℝ) ^ 2 := by
    have hpt0 : ∀ φ ∈ B0, ∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ ≤
        ((2 : ℝ) ^ (s ^ 2 + 1)) ^ 2 * (6 * ((2 : ℝ) ^ (s ^ 2)) ^ 4) * p ^ (4 * eT + 2) := by
      intro φ hφ
      have hcc4 : cc φ = 4 := (Finset.mem_filter.mp hφ).2
      have hno := cc_fin4_eq_four_iff _ hcc4
      have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (rangeFinset (φ i)) (rangeFinset (φ j)) := by
        intro i j hne
        by_contra hnd
        exact hno i j ⟨hne, hnd⟩
      -- Use hexpand_Y and evaluate each subset of Fin 4 by cardinality
      rw [hexpand_Y φ]
      have hcardJ : ∀ J : Finset (Fin 4),
          μ.real (⋂ i ∈ J, goodSet (φ i)) =
            if J.card = 0 then 1
            else if J.card = 1 then q₁
            else if J.card = 2 then q₁ ^ 2 * t
            else if J.card = 3 then q₁ ^ 3 * t ^ 3
            else q₁ ^ 4 * t ^ 6 := by
        intro J
        rcases hJ : J.card with _ | _ | _ | _ | _
        · have hJe : J = ∅ := Finset.card_eq_zero.mp hJ
          subst hJe; simp [measureReal_def]
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hJ
          simp [hq1_eq]
        · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hJ
          have hset : (⋂ i ∈ ({a, b} : Finset (Fin 4)), goodSet (φ i)) =
              goodSet (φ a) ∩ goodSet (φ b) := by ext ω; simp
          simp only [hset]
          exact hdisj2 (φ a) (φ b) (hdisj a b hab)
        · obtain ⟨a, b, c', hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hJ
          have hset : (⋂ i ∈ ({a, b, c'} : Finset (Fin 4)), goodSet (φ i)) =
              goodSet (φ a) ∩ goodSet (φ b) ∩ goodSet (φ c') := by ext ω; simp [and_assoc]
          simp only [hset]
          exact hdisj3 (φ a) (φ b) (φ c') (hdisj a b hab) (hdisj a c' hac) (hdisj b c' hbc)
        · have hJu : J = Finset.univ := Finset.eq_univ_of_card J (by
            have hle : J.card ≤ 4 := by simpa using Finset.card_le_univ J
            simp only [Fintype.card_fin]; omega)
          subst hJu
          have hset : (⋂ i ∈ (Finset.univ : Finset (Fin 4)), goodSet (φ i)) =
              goodSet (φ 0) ∩ goodSet (φ 1) ∩ goodSet (φ 2) ∩ goodSet (φ 3) := by
            ext ω; simp [Fin.forall_fin_succ, and_assoc]
          simp only [hset]
          exact hdisj4 (φ 0) (φ 1) (φ 2) (φ 3)
            (hdisj 0 1 (by decide)) (hdisj 0 2 (by decide)) (hdisj 0 3 (by decide))
            (hdisj 1 2 (by decide)) (hdisj 1 3 (by decide)) (hdisj 2 3 (by decide))
      have hsum_val :
          ∑ J : Finset (Fin 4), (-q₁) ^ (4 - J.card) * μ.real (⋂ i ∈ J, goodSet (φ i)) =
            q₁ ^ 4 * (t ^ 6 - 4 * t ^ 3 + 6 * t - 3) := by
        have h1 : ∀ J : Finset (Fin 4),
            (-q₁) ^ (4 - J.card) * μ.real (⋂ i ∈ J, goodSet (φ i)) =
            (-q₁) ^ (4 - J.card) *
              (if J.card = 0 then 1
               else if J.card = 1 then q₁
               else if J.card = 2 then q₁ ^ 2 * t
               else if J.card = 3 then q₁ ^ 3 * t ^ 3
               else q₁ ^ 4 * t ^ 6) := fun J => by rw [hcardJ J]
        simp_rw [h1]
        -- Group by cardinality m ∈ {0,1,2,3,4}
        have hfib : (∑ J : Finset (Fin 4),
            (-q₁) ^ (4 - J.card) *
              (if J.card = 0 then 1
               else if J.card = 1 then q₁
               else if J.card = 2 then q₁ ^ 2 * t
               else if J.card = 3 then q₁ ^ 3 * t ^ 3
               else q₁ ^ 4 * t ^ 6)) =
          ∑ m ∈ Finset.range 5, ∑ J ∈ (Finset.univ : Finset (Fin 4)).powersetCard m,
            (-q₁) ^ (4 - m) *
              (if m = 0 then 1
               else if m = 1 then q₁
               else if m = 2 then q₁ ^ 2 * t
               else if m = 3 then q₁ ^ 3 * t ^ 3
               else q₁ ^ 4 * t ^ 6) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range 5)
            (fun J _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ J)))]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hfilt : Finset.univ.filter (fun J : Finset (Fin 4) => J.card = m) =
              (Finset.univ : Finset (Fin 4)).powersetCard m := by
            ext J; simp
          rw [hfilt]
          refine Finset.sum_congr rfl fun J hJ => by rw [(Finset.mem_powersetCard.mp hJ).2]
        rw [hfib]
        simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have hc42 : Nat.choose 4 2 = 6 := by decide
        have hc43 : Nat.choose 4 3 = 4 := by decide
        rw [hc42, hc43]
        norm_num
        ring
      rw [hsum_val]
      have hfac : t ^ 6 - 4 * t ^ 3 + 6 * t - 3 = (t - 1) ^ 2 * (t ^ 4 + 2 * t ^ 3 + 3 * t ^ 2 - 3) := by
        ring
      rw [hfac]
      have hpoly_nonneg : 0 ≤ t ^ 4 + 2 * t ^ 3 + 3 * t ^ 2 - 3 := by
        have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht_ge1
        have ht3 : 1 ≤ t ^ 3 := one_le_pow₀ ht_ge1
        have ht4 : 1 ≤ t ^ 4 := one_le_pow₀ ht_ge1
        linarith
      have hpoly_le : t ^ 4 + 2 * t ^ 3 + 3 * t ^ 2 - 3 ≤ 6 * ((2 : ℝ) ^ (s ^ 2)) ^ 4 := by
        have h1 : t ^ 4 ≤ ((2 : ℝ) ^ (s ^ 2)) ^ 4 := pow_le_pow_left₀ (by linarith) ht_le 4
        have h2 : t ^ 3 ≤ t ^ 4 := pow_le_pow_right₀ ht_ge1 (by omega)
        have h3 : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ ht_ge1 (by omega)
        linarith
      have hq4 : q₁ ^ 4 ≤ p ^ (4 * eT) := by
        calc
          q₁ ^ 4 ≤ (p ^ eT) ^ 4 := pow_le_pow_left₀ hq1_nonneg hq1_le 4
          _ = p ^ (4 * eT) := by rw [← pow_mul, mul_comm eT 4]
      have ht_sq : (t - 1) ^ 2 ≤ ((2 : ℝ) ^ (s ^ 2 + 1) * p) ^ 2 :=
        pow_le_pow_left₀ (by linarith) ht_sub 2
      calc
        q₁ ^ 4 * ((t - 1) ^ 2 * (t ^ 4 + 2 * t ^ 3 + 3 * t ^ 2 - 3))
            ≤ p ^ (4 * eT) * (((2 : ℝ) ^ (s ^ 2 + 1) * p) ^ 2 * (6 * ((2 : ℝ) ^ (s ^ 2)) ^ 4)) := by
          refine mul_le_mul hq4
            (mul_le_mul ht_sq hpoly_le hpoly_nonneg (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) hpoly_nonneg) (pow_nonneg hp0 _)
        _ = ((2 : ℝ) ^ (s ^ 2 + 1)) ^ 2 * (6 * ((2 : ℝ) ^ (s ^ 2)) ^ 4) * p ^ (4 * eT + 2) := by
          rw [mul_pow, pow_add]; ring
    have hB0_card : (B0.card : ℝ) ≤ (n : ℝ) ^ (4 * k) := by
      have hcard : B0.card ≤ n ^ (4 * k) := by
        calc
          B0.card ≤ Fintype.card (Fin 4 → (V ↪ Fin n)) := Finset.card_le_univ B0
          _ ≤ Fintype.card (Fin 4 → V → Fin n) :=
            Fintype.card_le_of_injective (fun φ i => (φ i : V → Fin n))
              (fun φ1 φ2 h => funext fun i => DFunLike.ext' (congrFun h i))
          _ = n ^ (4 * k) := by
            simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            rw [← pow_mul, mul_comm k 4]
      exact_mod_cast hcard
    have hexp_eq : 4 * eT + 2 = 4 * k - 2 := by omega
    calc
      ∑ φ ∈ B0, ∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ
          ≤ ∑ _φ ∈ B0, ((2 : ℝ) ^ (s ^ 2 + 1)) ^ 2 * (6 * ((2 : ℝ) ^ (s ^ 2)) ^ 4) * p ^ (4 * eT + 2) :=
        Finset.sum_le_sum hpt0
      _ = (B0.card : ℝ) * (((2 : ℝ) ^ (s ^ 2 + 1)) ^ 2 * (6 * ((2 : ℝ) ^ (s ^ 2)) ^ 4) * p ^ (4 * eT + 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ (4 * k) *
          (((2 : ℝ) ^ (s ^ 2 + 1)) ^ 2 * (6 * ((2 : ℝ) ^ (s ^ 2)) ^ 4) * (Cc ^ (4 * k) / (n : ℝ) ^ (4 * eT + 2))) := by
        refine mul_le_mul hB0_card ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (hCc_pow (4 * eT + 2) (by omega)) (by positivity)
      _ = C0 * (n : ℝ) ^ 2 := by
        have hnp : (n : ℝ) ^ (4 * k) = (n : ℝ) ^ (4 * eT + 2) * (n : ℝ) ^ 2 := by
          rw [← pow_add]; congr 1; omega
        rw [hnp]
        have hne : (n : ℝ) ^ (4 * eT + 2) ≠ 0 := pow_ne_zero _ hn_pos.ne'
        dsimp only [C0]
        field_simp [hne]

  -- ===== BUCKET 1: Exactly one overlapping pair (cc = 3) =====
  -- Helper: bound for a fixed pair (a, b) with isolated (i3, i4)
  have hB1_pair : ∀ (a b i3 i4 : Fin 4),
      ({a, b, i3, i4} : Finset (Fin 4)) = Finset.univ →
      a ≠ b → a ≠ i3 → a ≠ i4 → b ≠ i3 → b ≠ i4 → i3 ≠ i4 →
      (∑ φ ∈ Finset.univ.filter (fun φ : Fin 4 → (V ↪ Fin n) =>
          ¬ Disjoint (rangeFinset (φ a)) (rangeFinset (φ b)) ∧
          Disjoint (rangeFinset (φ a)) (rangeFinset (φ i3)) ∧
          Disjoint (rangeFinset (φ a)) (rangeFinset (φ i4)) ∧
          Disjoint (rangeFinset (φ b)) (rangeFinset (φ i3)) ∧
          Disjoint (rangeFinset (φ b)) (rangeFinset (φ i4)) ∧
          Disjoint (rangeFinset (φ i3)) (rangeFinset (φ i4))),
        |∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ|) ≤ (C1a + C1b) * (n : ℝ) ^ 2 := by
    intro a b i3 i4 huniv hab ha3 ha4 hb3 hb4 h34
    set S_ab := Finset.univ.filter (fun φ : Fin 4 → (V ↪ Fin n) =>
      ¬ Disjoint (rangeFinset (φ a)) (rangeFinset (φ b)) ∧
      Disjoint (rangeFinset (φ a)) (rangeFinset (φ i3)) ∧
      Disjoint (rangeFinset (φ a)) (rangeFinset (φ i4)) ∧
      Disjoint (rangeFinset (φ b)) (rangeFinset (φ i3)) ∧
      Disjoint (rangeFinset (φ b)) (rangeFinset (φ i4)) ∧
      Disjoint (rangeFinset (φ i3)) (rangeFinset (φ i4)))
    -- Pointwise bound for each φ ∈ S_ab
    have hpt1 : ∀ φ ∈ S_ab,
        |∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ| ≤
          (((2 : ℝ) ^ (2 * s ^ 2 + 1)) ^ 2 + ((2 : ℝ) ^ (2 * s ^ 2)) ^ 2 * (2 : ℝ) ^ (s ^ 2 + 1)) *
            p * q₁ ^ 2 * μ.real (goodSet (φ a) ∩ goodSet (φ b)) +
          (2 * ((2 : ℝ) ^ (s ^ 2 + 1)) * (2 * ((2 : ℝ) ^ (s ^ 2)) ^ 2) + (2 : ℝ) ^ (s ^ 2 + 1)) *
            p * q₁ ^ 4 := by
      intro φ hφ
      have hcond := (Finset.mem_filter.mp hφ).2
      rcases hcond with ⟨_, hda3, hda4, hdb3, hdb4, hd34⟩
      have hprod4 : ∀ ω, (∏ i : Fin 4, Y (φ i) ω) =
          Y (φ a) ω * Y (φ b) ω * Y (φ i3) ω * Y (φ i4) ω := by
        intro ω
        rw [← huniv]
        rw [Finset.prod_insert (by simp [hab, ha3, ha4]),
            Finset.prod_insert (by simp [hb3, hb4]),
            Finset.prod_insert (by simp [h34]),
            Finset.prod_singleton]
        ring
      -- Decompose Y_a * Y_b * Y_3 * Y_4 into 4 pieces
      let f1 : Ω → ℝ := fun ω => ind (φ a) ω * ind (φ b) ω * (Y (φ i3) ω * Y (φ i4) ω)
      let f2 : Ω → ℝ := fun ω => ind (φ a) ω * (Y (φ i3) ω * Y (φ i4) ω)
      let f3 : Ω → ℝ := fun ω => ind (φ b) ω * (Y (φ i3) ω * Y (φ i4) ω)
      let f4 : Ω → ℝ := fun ω => Y (φ i3) ω * Y (φ i4) ω
      have hdecomp : ∀ ω, (∏ i : Fin 4, Y (φ i) ω) =
          f1 ω - q₁ * f2 ω - q₁ * f3 ω + q₁ ^ 2 * f4 ω := by
        intro ω; rw [hprod4 ω]; dsimp [f1, f2, f3, f4, Y]; ring
      -- Helper to integrate products of indicators with Y_3 * Y_4
      have hint_ind_set : ∀ (E : Set Ω) (g : Ω → ℝ), MeasurableSet E →
          (∀ ω, g ω = if ω ∈ E then (1 : ℝ) else 0) →
          (∫ ω, g ω * (Y (φ i3) ω * Y (φ i4) ω) ∂μ) =
            μ.real (E ∩ goodSet (φ i3) ∩ goodSet (φ i4))
            - q₁ * μ.real (E ∩ goodSet (φ i3))
            - q₁ * μ.real (E ∩ goodSet (φ i4))
            + q₁ ^ 2 * μ.real E := by
        intro E g hE hg
        let g1 : Ω → ℝ := (E ∩ goodSet (φ i3) ∩ goodSet (φ i4)).indicator (fun _ => (1 : ℝ))
        let g2 : Ω → ℝ := (E ∩ goodSet (φ i3)).indicator (fun _ => (1 : ℝ))
        let g3 : Ω → ℝ := (E ∩ goodSet (φ i4)).indicator (fun _ => (1 : ℝ))
        let g4 : Ω → ℝ := E.indicator (fun _ => (1 : ℝ))
        have hrewrite : ∀ ω, g ω * (Y (φ i3) ω * Y (φ i4) ω) =
            g1 ω - q₁ * g2 ω - q₁ * g3 ω + q₁ ^ 2 * g4 ω := by
          intro ω; rw [hg ω]; dsimp [g1, g2, g3, g4, Set.indicator, Y, ind]; by_cases h1 : ω ∈ E <;>
            by_cases h2 : ω ∈ goodSet (φ i3) <;> by_cases h3 : ω ∈ goodSet (φ i4) <;>
            simp [h1, h2, h3] <;> ring
        simp_rw [hrewrite]
        have hi1 : Integrable g1 μ :=
          (integrable_const (1 : ℝ)).indicator ((hE.inter (hgood_meas (φ i3))).inter (hgood_meas (φ i4)))
        have hi2 : Integrable (fun ω => q₁ * g2 ω) μ :=
          ((integrable_const (1 : ℝ)).indicator (hE.inter (hgood_meas (φ i3)))).const_mul q₁
        have hi3 : Integrable (fun ω => q₁ * g3 ω) μ :=
          ((integrable_const (1 : ℝ)).indicator (hE.inter (hgood_meas (φ i4)))).const_mul q₁
        have hi4 : Integrable (fun ω => q₁ ^ 2 * g4 ω) μ :=
          ((integrable_const (1 : ℝ)).indicator hE).const_mul (q₁ ^ 2)
        have hi12 : Integrable (fun ω => g1 ω - q₁ * g2 ω) μ := hi1.sub hi2
        have hi123 : Integrable (fun ω => g1 ω - q₁ * g2 ω - q₁ * g3 ω) μ := hi12.sub hi3
        rw [integral_add hi123 hi4, integral_sub hi12 hi3, integral_sub hi1 hi2,
            integral_const_mul, integral_const_mul, integral_const_mul]
        simp only [g1, g2, g3, g4,
            integral_indicator_const _ ((hE.inter (hgood_meas (φ i3))).inter (hgood_meas (φ i4))),
            integral_indicator_const _ (hE.inter (hgood_meas (φ i3))),
            integral_indicator_const _ (hE.inter (hgood_meas (φ i4))),
            integral_indicator_const _ hE, smul_eq_mul, mul_one]
      -- Compute ∫ f1 using EdgeBlock factorization
      set d_ab := (interiorImage T o r (φ a) ∪ interiorImage T o r (φ b)).card
      have hd_ab_le : d_ab ≤ 2 * s := by
        calc
          d_ab ≤ (interiorImage T o r (φ a)).card + (interiorImage T o r (φ b)).card :=
            Finset.card_union_le _ _
          _ = s + s := by
            rw [interiorImage, interiorImage,
                Finset.card_image_of_injective _ (φ a).injective,
                Finset.card_image_of_injective _ (φ b).injective]
          _ = 2 * s := by ring
      set u : ℝ := ((1 - p)⁻¹) ^ (d_ab * s)
      have hu_bounds := inv_one_sub_pow_bounds hp0 hp_half (d_ab * s)
      have hu_ge1 : 1 ≤ u := hu_bounds.1
      have hu_le : u ≤ (2 : ℝ) ^ (2 * s ^ 2) := by
        calc
          u ≤ (2 : ℝ) ^ (d_ab * s) := hu_bounds.2.1
          _ ≤ (2 : ℝ) ^ (2 * s ^ 2) := pow_le_pow_right₀ (by norm_num) (by
            have : d_ab * s ≤ 2 * s * s := Nat.mul_le_mul_right s hd_ab_le
            linarith [show 2 * s * s = 2 * s ^ 2 by ring])
      have hu_sub : u - 1 ≤ (2 : ℝ) ^ (2 * s ^ 2 + 1) * p := by
        calc
          u - 1 ≤ (2 : ℝ) ^ (d_ab * s + 1) * p := hu_bounds.2.2
          _ ≤ (2 : ℝ) ^ (2 * s ^ 2 + 1) * p := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (by
              have : d_ab * s ≤ 2 * s * s := Nat.mul_le_mul_right s hd_ab_le
              linarith [show 2 * s * s = 2 * s ^ 2 by ring])) hp0
      have hq_ab_c : ∀ (j : Fin 4),
          Disjoint (rangeFinset (φ a)) (rangeFinset (φ j)) →
          Disjoint (rangeFinset (φ b)) (rangeFinset (φ j)) →
          μ.real (goodSet (φ a) ∩ goodSet (φ b) ∩ goodSet (φ j)) =
            μ.real (goodSet (φ a) ∩ goodSet (φ b)) * q₁ * u := by
        intro j hdaj hdbj
        have h := edgeBlock_disjoint_factor μ hp0 hp1 ε_n hmeas hindep hbern
          (edgeBlock_union (edgeBlock_of_emb T o r (φ a)) (edgeBlock_of_emb T o r (φ b)))
          (edgeBlock_of_emb T o r (φ j))
          (Finset.disjoint_union_left.mpr ⟨hdaj, hdbj⟩)
        have hset1 : {ω | (∀ ed ∈ presentEdges T (φ a) ∪ presentEdges T (φ b), ε_n ed ω = true) ∧
                          (∀ ed ∈ absentEdges T o r (φ a) ∪ absentEdges T o r (φ b), ε_n ed ω = false)} =
            goodSet (φ a) ∩ goodSet (φ b) := by
          ext ω; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, goodSet, Good, Finset.mem_union, or_imp, forall_and]; tauto
        have hset2 : {ω | ((∀ ed ∈ presentEdges T (φ a) ∪ presentEdges T (φ b), ε_n ed ω = true) ∧
                           (∀ ed ∈ absentEdges T o r (φ a) ∪ absentEdges T o r (φ b), ε_n ed ω = false)) ∧
                          ((∀ ed ∈ presentEdges T (φ j), ε_n ed ω = true) ∧
                           (∀ ed ∈ absentEdges T o r (φ j), ε_n ed ω = false))} =
            goodSet (φ a) ∩ goodSet (φ b) ∩ goodSet (φ j) := by
          ext ω; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, goodSet, Good, Finset.mem_union, or_imp, forall_and]; tauto
        rw [hset2, hset1] at h
        rw [h]
        have hIj : (interiorImage T o r (φ j)).card = s :=
          Finset.card_image_of_injective _ (φ j).injective
        change μ.real (goodSet (φ a) ∩ goodSet (φ b)) * μ.real (goodSet (φ j)) *
            ((1 - p)⁻¹) ^ (d_ab * (interiorImage T o r (φ j)).card) = _
        rw [hq1_eq (φ j), hIj]
      have hq_ab_34 :
          μ.real (goodSet (φ a) ∩ goodSet (φ b) ∩ goodSet (φ i3) ∩ goodSet (φ i4)) =
            μ.real (goodSet (φ a) ∩ goodSet (φ b)) * q₁ ^ 2 * (u ^ 2 * t) := by
        have hb123 := edgeBlock_union
          (edgeBlock_union (edgeBlock_of_emb T o r (φ a)) (edgeBlock_of_emb T o r (φ b)))
          (edgeBlock_of_emb T o r (φ i3))
        have hd123_4 : Disjoint ((rangeFinset (φ a) ∪ rangeFinset (φ b)) ∪ rangeFinset (φ i3))
            (rangeFinset (φ i4)) :=
          Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hda4, hdb4⟩, hd34⟩
        have h := edgeBlock_disjoint_factor μ hp0 hp1 ε_n hmeas hindep hbern
          hb123 (edgeBlock_of_emb T o r (φ i4)) hd123_4
        have hset123 : {ω | (∀ ed ∈ (presentEdges T (φ a) ∪ presentEdges T (φ b)) ∪ presentEdges T (φ i3), ε_n ed ω = true) ∧
                            (∀ ed ∈ (absentEdges T o r (φ a) ∪ absentEdges T o r (φ b)) ∪ absentEdges T o r (φ i3), ε_n ed ω = false)} =
            goodSet (φ a) ∩ goodSet (φ b) ∩ goodSet (φ i3) := by
          ext ω; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, goodSet, Good, Finset.mem_union, or_imp, forall_and]; tauto
        have hset1234 : {ω | ((∀ ed ∈ (presentEdges T (φ a) ∪ presentEdges T (φ b)) ∪ presentEdges T (φ i3), ε_n ed ω = true) ∧
                              (∀ ed ∈ (absentEdges T o r (φ a) ∪ absentEdges T o r (φ b)) ∪ absentEdges T o r (φ i3), ε_n ed ω = false)) ∧
                             ((∀ ed ∈ presentEdges T (φ i4), ε_n ed ω = true) ∧
                              (∀ ed ∈ absentEdges T o r (φ i4), ε_n ed ω = false))} =
            goodSet (φ a) ∩ goodSet (φ b) ∩ goodSet (φ i3) ∩ goodSet (φ i4) := by
          ext ω; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, goodSet, Good, Finset.mem_union, or_imp, forall_and]; tauto
        rw [hset1234, hset123] at h
        have hId : Disjoint (interiorImage T o r (φ a) ∪ interiorImage T o r (φ b))
            (interiorImage T o r (φ i3)) :=
          Finset.disjoint_union_left.mpr
            ⟨Disjoint.mono (edgeBlock_of_emb T o r (φ a)).sub (edgeBlock_of_emb T o r (φ i3)).sub hda3,
             Disjoint.mono (edgeBlock_of_emb T o r (φ b)).sub (edgeBlock_of_emb T o r (φ i3)).sub hdb3⟩
        have hI123 : ((interiorImage T o r (φ a) ∪ interiorImage T o r (φ b)) ∪
            interiorImage T o r (φ i3)).card = d_ab + s := by
          rw [Finset.card_union_of_disjoint hId]
          congr 1
          exact Finset.card_image_of_injective _ (φ i3).injective
        have hI4 : (interiorImage T o r (φ i4)).card = s :=
          Finset.card_image_of_injective _ (φ i4).injective
        rw [h, hI123, hI4, hq_ab_c i3 hda3 hdb3]
        change (μ.real (goodSet (φ a) ∩ goodSet (φ b)) * q₁ * u) * μ.real (goodSet (φ i4)) *
            ((1 - p)⁻¹) ^ ((d_ab + s) * s) = _
        rw [hq1_eq (φ i4)]
        have hpow : ((1 - p)⁻¹) ^ ((d_ab + s) * s) = u * t := by
          rw [add_mul, pow_add, ← sq]
        rw [hpow]; ring
      -- Integrability of f1, f2, f3, f4
      have hbound_f : ∀ (E : Set Ω) (g : Ω → ℝ), MeasurableSet E →
          (∀ ω, g ω = if ω ∈ E then (1 : ℝ) else 0) →
          Integrable (fun ω => g ω * (Y (φ i3) ω * Y (φ i4) ω)) μ := by
        intro E g hE hg
        have hgeq : g = fun ω => if ω ∈ E then (1 : ℝ) else 0 := funext hg
        rw [hgeq]
        have h1 : Integrable (fun ω => if ω ∈ E then (1 : ℝ) else 0) μ :=
          integrable_indicator_one μ hE
        have h2 : AEStronglyMeasurable (fun ω => (if ω ∈ E then (1 : ℝ) else 0) * (Y (φ i3) ω * Y (φ i4) ω)) μ :=
          h1.aestronglyMeasurable.mul ((hY_int (φ i3)).aestronglyMeasurable.mul (hY_int (φ i4)).aestronglyMeasurable)
        refine Integrable.of_bound h2 ((1 + q₁) ^ 2) (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have he : |if ω ∈ E then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
        have h3 : |Y (φ i3) ω| ≤ 1 + q₁ := by
          have : |ind (φ i3) ω| ≤ 1 := by dsimp [ind]; split_ifs <;> norm_num
          calc |ind (φ i3) ω - q₁| ≤ |ind (φ i3) ω| + |q₁| := abs_sub _ _
            _ ≤ 1 + q₁ := by rw [abs_of_nonneg hq1_nonneg]; linarith
        have h4 : |Y (φ i4) ω| ≤ 1 + q₁ := by
          have : |ind (φ i4) ω| ≤ 1 := by dsimp [ind]; split_ifs <;> norm_num
          calc |ind (φ i4) ω - q₁| ≤ |ind (φ i4) ω| + |q₁| := abs_sub _ _
            _ ≤ 1 + q₁ := by rw [abs_of_nonneg hq1_nonneg]; linarith
        calc
          |if ω ∈ E then (1 : ℝ) else 0| * (|Y (φ i3) ω| * |Y (φ i4) ω|)
              ≤ 1 * ((1 + q₁) * (1 + q₁)) :=
            mul_le_mul he (mul_le_mul h3 h4 (abs_nonneg _) (by linarith)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
          _ = (1 + q₁) ^ 2 := by ring
      have hint_f1 : Integrable f1 μ :=
        hbound_f (goodSet (φ a) ∩ goodSet (φ b)) (fun ω => ind (φ a) ω * ind (φ b) ω)
          ((hgood_meas _).inter (hgood_meas _)) (fun ω => by
            dsimp [ind]; by_cases h1 : ω ∈ goodSet (φ a) <;>
              by_cases h2 : ω ∈ goodSet (φ b) <;> simp [h1, h2])
      have hint_f2 : Integrable f2 μ := hbound_f _ (ind (φ a)) (hgood_meas _) (fun _ => rfl)
      have hint_f3 : Integrable f3 μ := hbound_f _ (ind (φ b)) (hgood_meas _) (fun _ => rfl)
      have hint_f4 : Integrable f4 μ := by
        have hf4' : f4 = fun ω => (1 : ℝ) * (Y (φ i3) ω * Y (φ i4) ω) := by ext ω; simp [f4]
        rw [hf4']
        exact hbound_f Set.univ (fun _ => (1 : ℝ)) MeasurableSet.univ (fun _ => by simp)
      have hval1 : ∫ ω, f1 ω ∂μ =
          μ.real (goodSet (φ a) ∩ goodSet (φ b)) * q₁ ^ 2 * (u ^ 2 * t - 2 * u + 1) := by
        have h1s := hint_ind_set (goodSet (φ a) ∩ goodSet (φ b)) (fun ω => ind (φ a) ω * ind (φ b) ω)
          ((hgood_meas _).inter (hgood_meas _)) (fun ω => by
            dsimp [ind]; by_cases h1 : ω ∈ goodSet (φ a) <;>
              by_cases h2 : ω ∈ goodSet (φ b) <;> simp [h1, h2])
        change ∫ ω, (ind (φ a) ω * ind (φ b) ω) * (Y (φ i3) ω * Y (φ i4) ω) ∂μ = _
        rw [h1s, hq_ab_34, hq_ab_c i3 hda3 hdb3, hq_ab_c i4 hda4 hdb4]
        ring
      have hval2 : ∫ ω, f2 ω ∂μ = q₁ ^ 3 * (t ^ 3 - 2 * t + 1) := by
        have h2s := hint_ind_set (goodSet (φ a)) (ind (φ a)) (hgood_meas (φ a)) (fun _ => rfl)
        change ∫ ω, ind (φ a) ω * (Y (φ i3) ω * Y (φ i4) ω) ∂μ = _
        rw [h2s, hdisj3 (φ a) (φ i3) (φ i4) hda3 hda4 hd34,
          hdisj2 (φ a) (φ i3) hda3, hdisj2 (φ a) (φ i4) hda4, hq1_eq (φ a)]
        ring
      have hval3 : ∫ ω, f3 ω ∂μ = q₁ ^ 3 * (t ^ 3 - 2 * t + 1) := by
        have h3s := hint_ind_set (goodSet (φ b)) (ind (φ b)) (hgood_meas (φ b)) (fun _ => rfl)
        change ∫ ω, ind (φ b) ω * (Y (φ i3) ω * Y (φ i4) ω) ∂μ = _
        rw [h3s, hdisj3 (φ b) (φ i3) (φ i4) hdb3 hdb4 hd34,
          hdisj2 (φ b) (φ i3) hdb3, hdisj2 (φ b) (φ i4) hdb4, hq1_eq (φ b)]
        ring
      have hval4 : ∫ ω, f4 ω ∂μ = q₁ ^ 2 * (t - 1) := by
        have h4s := hint_ind_set Set.univ (fun _ => (1 : ℝ)) MeasurableSet.univ (fun _ => by simp)
        have h4eq : ∫ ω, f4 ω ∂μ = ∫ ω, (1 : ℝ) * (Y (φ i3) ω * Y (φ i4) ω) ∂μ := by simp [f4]
        rw [h4eq, h4s]
        have huniv1 : μ.real Set.univ = 1 := by simp [measureReal_def]
        simp only [Set.univ_inter, huniv1]
        rw [hdisj2 (φ i3) (φ i4) hd34, hq1_eq (φ i3), hq1_eq (φ i4)]
        ring
      simp_rw [hdecomp]
      have hint12 : Integrable (fun ω => f1 ω - q₁ * f2 ω) μ :=
        hint_f1.sub (hint_f2.const_mul q₁)
      have hint123 : Integrable (fun ω => f1 ω - q₁ * f2 ω - q₁ * f3 ω) μ :=
        hint12.sub (hint_f3.const_mul q₁)
      rw [integral_add hint123 (hint_f4.const_mul (q₁ ^ 2)),
          integral_sub hint12 (hint_f3.const_mul q₁),
          integral_sub hint_f1 (hint_f2.const_mul q₁),
          integral_const_mul, integral_const_mul, integral_const_mul,
          hval1, hval2, hval3, hval4]
      -- Bound each term by triangle inequality
      have hu_term_nonneg : 0 ≤ u ^ 2 * t - 2 * u + 1 := by
        have : u ^ 2 * t - 2 * u + 1 = (u - 1) ^ 2 + u ^ 2 * (t - 1) := by ring
        rw [this]; exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith))
      have hu_term_le : u ^ 2 * t - 2 * u + 1 ≤
          (((2 : ℝ) ^ (2 * s ^ 2 + 1)) ^ 2 + ((2 : ℝ) ^ (2 * s ^ 2)) ^ 2 * (2 : ℝ) ^ (s ^ 2 + 1)) * p := by
        have h1 : (u - 1) ^ 2 ≤ ((2 : ℝ) ^ (2 * s ^ 2 + 1)) ^ 2 * p := by
          have hp_sq : p ^ 2 ≤ p := by nlinarith
          calc
            (u - 1) ^ 2 ≤ ((2 : ℝ) ^ (2 * s ^ 2 + 1) * p) ^ 2 :=
              pow_le_pow_left₀ (by linarith) hu_sub 2
            _ = ((2 : ℝ) ^ (2 * s ^ 2 + 1)) ^ 2 * p ^ 2 := by ring
            _ ≤ ((2 : ℝ) ^ (2 * s ^ 2 + 1)) ^ 2 * p :=
              mul_le_mul_of_nonneg_left hp_sq (sq_nonneg _)
        have h2 : u ^ 2 * (t - 1) ≤ ((2 : ℝ) ^ (2 * s ^ 2)) ^ 2 * ((2 : ℝ) ^ (s ^ 2 + 1) * p) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hu_le 2) ht_sub (by linarith) (sq_nonneg _)
        have hEq : u ^ 2 * t - 2 * u + 1 = (u - 1) ^ 2 + u ^ 2 * (t - 1) := by ring
        rw [hEq]; linarith
      have ht3_nonneg : 0 ≤ t ^ 3 - 2 * t + 1 := by
        have : t ^ 3 - 2 * t + 1 = (t - 1) * (t ^ 2 + t - 1) := by ring
        rw [this]
        have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht_ge1
        exact mul_nonneg (by linarith) (by linarith)
      have ht3_le : t ^ 3 - 2 * t + 1 ≤ (2 : ℝ) ^ (s ^ 2 + 1) * (2 * ((2 : ℝ) ^ (s ^ 2)) ^ 2) * p := by
        have hEq : t ^ 3 - 2 * t + 1 = (t - 1) * (t ^ 2 + t - 1) := by ring
        rw [hEq]
        have hpoly : t ^ 2 + t - 1 ≤ 2 * ((2 : ℝ) ^ (s ^ 2)) ^ 2 := by
          have h1 : t ^ 2 ≤ ((2 : ℝ) ^ (s ^ 2)) ^ 2 := pow_le_pow_left₀ (by linarith) ht_le 2
          have h2 : t ≤ t ^ 2 := by nlinarith
          linarith
        have hpolyn : 0 ≤ t ^ 2 + t - 1 := by
          have : 1 ≤ t ^ 2 := one_le_pow₀ ht_ge1; linarith
        calc
          (t - 1) * (t ^ 2 + t - 1) ≤ ((2 : ℝ) ^ (s ^ 2 + 1) * p) * (2 * ((2 : ℝ) ^ (s ^ 2)) ^ 2) :=
            mul_le_mul ht_sub hpoly hpolyn (by positivity)
          _ = (2 : ℝ) ^ (s ^ 2 + 1) * (2 * ((2 : ℝ) ^ (s ^ 2)) ^ 2) * p := by ring
      have htri : |μ.real (goodSet (φ a) ∩ goodSet (φ b)) * q₁ ^ 2 * (u ^ 2 * t - 2 * u + 1)
            - q₁ * (q₁ ^ 3 * (t ^ 3 - 2 * t + 1))
            - q₁ * (q₁ ^ 3 * (t ^ 3 - 2 * t + 1))
            + q₁ ^ 2 * (q₁ ^ 2 * (t - 1))| ≤
          |μ.real (goodSet (φ a) ∩ goodSet (φ b)) * q₁ ^ 2 * (u ^ 2 * t - 2 * u + 1)|
            + |q₁ ^ 4 * (t ^ 3 - 2 * t + 1)| + |q₁ ^ 4 * (t ^ 3 - 2 * t + 1)|
            + |q₁ ^ 4 * (t - 1)| := by
        have h1 : ∀ w x y z : ℝ, |w - x - y + z| ≤ |w| + |x| + |y| + |z| := fun w x y z => by
          calc
            |w - x - y + z| ≤ |w - x - y| + |z| := abs_add_le _ _
            _ ≤ |w - x| + |y| + |z| := by linarith [abs_sub (w - x) y]
            _ ≤ |w| + |x| + |y| + |z| := by linarith [abs_sub w x]
        have h2 := h1 (μ.real (goodSet (φ a) ∩ goodSet (φ b)) * q₁ ^ 2 * (u ^ 2 * t - 2 * u + 1))
          (q₁ * (q₁ ^ 3 * (t ^ 3 - 2 * t + 1))) (q₁ * (q₁ ^ 3 * (t ^ 3 - 2 * t + 1)))
          (q₁ ^ 2 * (q₁ ^ 2 * (t - 1)))
        convert h2 using 2 <;> ring_nf
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg measureReal_nonneg (sq_nonneg _)) hu_term_nonneg),
          abs_of_nonneg (mul_nonneg (pow_nonneg hq1_nonneg 4) ht3_nonneg),
          abs_of_nonneg (mul_nonneg (pow_nonneg hq1_nonneg 4) (by linarith))] at htri
      have hb1 : μ.real (goodSet (φ a) ∩ goodSet (φ b)) * q₁ ^ 2 * (u ^ 2 * t - 2 * u + 1) ≤
          (((2 : ℝ) ^ (2 * s ^ 2 + 1)) ^ 2 + ((2 : ℝ) ^ (2 * s ^ 2)) ^ 2 * (2 : ℝ) ^ (s ^ 2 + 1)) *
            p * q₁ ^ 2 * μ.real (goodSet (φ a) ∩ goodSet (φ b)) := by
        have hmul := mul_le_mul_of_nonneg_left hu_term_le
          (mul_nonneg (measureReal_nonneg (μ := μ) (s := goodSet (φ a) ∩ goodSet (φ b))) (sq_nonneg q₁))
        linarith
      have hb2 : q₁ ^ 4 * (t ^ 3 - 2 * t + 1) ≤
          (2 : ℝ) ^ (s ^ 2 + 1) * (2 * ((2 : ℝ) ^ (s ^ 2)) ^ 2) * p * q₁ ^ 4 := by
        have := mul_le_mul_of_nonneg_left ht3_le (pow_nonneg hq1_nonneg 4)
        linarith
      have hb3 : q₁ ^ 4 * (t - 1) ≤ (2 : ℝ) ^ (s ^ 2 + 1) * p * q₁ ^ 4 := by
        have := mul_le_mul_of_nonneg_left ht_sub (pow_nonneg hq1_nonneg 4)
        linarith
      linarith
    -- Now sum the two pieces over S_ab via projection to pairs (φ_a, φ_b) and (φ_i3, φ_i4)
    let Ov2 := Finset.univ.filter (fun ψ : Fin 2 → (V ↪ Fin n) =>
      ¬ Disjoint (rangeFinset (ψ 0)) (rangeFinset (ψ 1)))
    -- Sum of q_ab over Ov2 is ≤ 2*k * (2k)^(2k) * Cc^(2k) * n
    have hsum_qab : (∑ ψ ∈ Ov2, μ.real (goodSet (ψ 0) ∩ goodSet (ψ 1))) ≤
        (2 * k : ℝ) * ((2 * k : ℝ) ^ (2 * k)) * Cc ^ (2 * k) * (n : ℝ) := by
      have hterm : ∀ ψ ∈ Ov2,
          μ.real (goodSet (ψ 0) ∩ goodSet (ψ 1)) ≤
            p ^ ((rangeFinset (ψ 0) ∪ rangeFinset (ψ 1)).card - 1) := by
        intro ψ hψ
        have hnd : ¬ Disjoint (rangeFinset (ψ 0)) (rangeFinset (ψ 1)) := (Finset.mem_filter.mp hψ).2
        have hsub : goodSet (ψ 0) ∩ goodSet (ψ 1) ⊆
            {ω | (∀ ed ∈ presentEdges T (ψ 0) ∪ presentEdges T (ψ 1), ε_n ed ω = true) ∧
                 (∀ ed ∈ (∅ : Finset (Edge n)), ε_n ed ω = false)} := by
          intro ω ⟨h0, h1⟩
          refine ⟨fun ed hed => ?_, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
          rw [Finset.mem_union] at hed
          rcases hed with h | h
          · exact h0.1 ed h
          · exact h1.1 ed h
        have hle1 : μ.real (goodSet (ψ 0) ∩ goodSet (ψ 1)) ≤
            p ^ (presentEdges T (ψ 0) ∪ presentEdges T (ψ 1)).card := by
          have hm := measureReal_mono (μ := μ) hsub
          have hc := meas_cylinder μ hp0 hp1.le ε_n hmeas hindep hbern
            (presentEdges T (ψ 0) ∪ presentEdges T (ψ 1)) ∅ (Finset.disjoint_empty_right _)
          simp only [Finset.card_empty, pow_zero, mul_one] at hc
          linarith
        -- Edges ≥ |U| - 1 because overlapGraph on Fin 2 has 1 connected component!
        have hedge := edges_ge_verts_sub_cc T hTree ψ Finset.univ
        have hUeq : (Finset.univ.biUnion (fun i : Fin 2 => rangeFinset (ψ i))) =
            rangeFinset (ψ 0) ∪ rangeFinset (ψ 1) := by
          ext x; simp [Fin.exists_fin_two]
        have hEeq : (Finset.univ.biUnion (fun i : Fin 2 => presentEdges T (ψ i))) =
            presentEdges T (ψ 0) ∪ presentEdges T (ψ 1) := by
          ext x; simp [Fin.exists_fin_two]
        have hcc1 : Fintype.card ((overlapGraph (fun i : Fin 2 => rangeFinset (ψ i))).induce
            ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))).ConnectedComponent = 1 := by
          set G2 := (overlapGraph (fun i : Fin 2 => rangeFinset (ψ i))).induce
            ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))
          have hadj01 : G2.Adj ⟨0, Finset.mem_univ _⟩ ⟨1, Finset.mem_univ _⟩ :=
            ⟨by decide, hnd⟩
          have hsub : Subsingleton G2.ConnectedComponent := by
            constructor
            intro C1 C2
            obtain ⟨x, rfl⟩ := Quot.exists_rep C1
            obtain ⟨y, rfl⟩ := Quot.exists_rep C2
            have hx : x = ⟨0, Finset.mem_univ _⟩ ∨ x = ⟨1, Finset.mem_univ _⟩ := by
              rcases x with ⟨x, hx⟩; fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
            have hy : y = ⟨0, Finset.mem_univ _⟩ ∨ y = ⟨1, Finset.mem_univ _⟩ := by
              rcases y with ⟨y, hy⟩; fin_cases y <;> [exact Or.inl rfl; exact Or.inr rfl]
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · rfl
            · exact SimpleGraph.ConnectedComponent.sound hadj01.reachable
            · exact SimpleGraph.ConnectedComponent.sound hadj01.symm.reachable
            · rfl
          exact Fintype.card_eq_one_iff.mpr
            ⟨G2.connectedComponentMk ⟨0, Finset.mem_univ _⟩, fun C => hsub.elim C _⟩
        rw [hUeq, hEeq, hcc1] at hedge
        calc
          μ.real (goodSet (ψ 0) ∩ goodSet (ψ 1))
              ≤ p ^ (presentEdges T (ψ 0) ∪ presentEdges T (ψ 1)).card := hle1
          _ ≤ p ^ ((rangeFinset (ψ 0) ∪ rangeFinset (ψ 1)).card - 1) :=
            pow_le_pow_of_le_one hp0 hp1.le (by omega)
      -- Group Ov2 by m = |range(ψ 0) ∪ range(ψ 1)| ∈ {1, ..., 2k - 1}
      have hU_lt : ∀ ψ ∈ Ov2,
          1 ≤ (Finset.univ.biUnion (fun i : Fin 2 => rangeFinset (ψ i))).card ∧
          (Finset.univ.biUnion (fun i : Fin 2 => rangeFinset (ψ i))).card ≤ 2 * k - 1 := by
        intro ψ hψ
        have hnd : ¬ Disjoint (rangeFinset (ψ 0)) (rangeFinset (ψ 1)) := (Finset.mem_filter.mp hψ).2
        have hUeq : (Finset.univ.biUnion (fun i : Fin 2 => rangeFinset (ψ i))) =
            rangeFinset (ψ 0) ∪ rangeFinset (ψ 1) := by ext x; simp [Fin.exists_fin_two]
        rw [hUeq]
        have h0 : (rangeFinset (ψ 0)).card = k := by
          rw [rangeFinset, Finset.card_image_of_injective _ (ψ 0).injective, Finset.card_univ]
        have h1 : (rangeFinset (ψ 1)).card = k := by
          rw [rangeFinset, Finset.card_image_of_injective _ (ψ 1).injective, Finset.card_univ]
        have hinter : 1 ≤ (rangeFinset (ψ 0) ∩ rangeFinset (ψ 1)).card := by
          rw [Finset.not_disjoint_iff] at hnd
          rcases hnd with ⟨w, hw0, hw1⟩
          exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hw0, hw1⟩⟩
        have hsum := Finset.card_union_add_card_inter (rangeFinset (ψ 0)) (rangeFinset (ψ 1))
        have hge : k ≤ (rangeFinset (ψ 0) ∪ rangeFinset (ψ 1)).card := by
          rw [← h0]; exact Finset.card_le_card Finset.subset_union_left
        omega
      calc
        ∑ ψ ∈ Ov2, μ.real (goodSet (ψ 0) ∩ goodSet (ψ 1))
            ≤ ∑ m ∈ Finset.Icc 1 (2 * k),
              ∑ ψ ∈ Finset.univ.filter (fun ψ : Fin 2 → (V ↪ Fin n) =>
                (Finset.univ.biUnion (fun i => rangeFinset (ψ i))).card = m),
                p ^ (m - 1) := by
          rw [← Finset.sum_fiberwise_of_maps_to
            (g := fun ψ : Fin 2 → (V ↪ Fin n) => (Finset.univ.biUnion (fun i => rangeFinset (ψ i))).card)
            (t := Finset.Icc 1 (2 * k))
            (fun ψ hψ => Finset.mem_Icc.mpr ⟨(hU_lt ψ hψ).1, by have := (hU_lt ψ hψ).2; omega⟩)]
          refine Finset.sum_le_sum fun m _ => ?_
          calc
            ∑ ψ ∈ Ov2.filter (fun ψ => (Finset.univ.biUnion (fun i => rangeFinset (ψ i))).card = m),
                μ.real (goodSet (ψ 0) ∩ goodSet (ψ 1))
              ≤ ∑ ψ ∈ Ov2.filter (fun ψ => (Finset.univ.biUnion (fun i => rangeFinset (ψ i))).card = m),
                  p ^ (m - 1) := by
                refine Finset.sum_le_sum fun ψ hψ => ?_
                have hψ' := Finset.mem_filter.mp hψ
                have hUeq : (Finset.univ.biUnion (fun i : Fin 2 => rangeFinset (ψ i))) =
                    rangeFinset (ψ 0) ∪ rangeFinset (ψ 1) := by ext x; simp [Fin.exists_fin_two]
                rw [← hψ'.2, hUeq]
                exact hterm ψ hψ'.1
            _ ≤ ∑ ψ ∈ Finset.univ.filter (fun ψ : Fin 2 → (V ↪ Fin n) =>
                  (Finset.univ.biUnion (fun i => rangeFinset (ψ i))).card = m), p ^ (m - 1) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (Finset.subset_univ _))
                  (fun _ _ _ => pow_nonneg hp0 _)
        _ ≤ ∑ m ∈ Finset.Icc 1 (2 * k), ((2 * k : ℝ) ^ (2 * k)) * Cc ^ (2 * k) * (n : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm2 : m ≤ 2 * k := (Finset.mem_Icc.mp hm).2
          have hcnt : ((Finset.univ.filter (fun ψ : Fin 2 → (V ↪ Fin n) =>
              (Finset.univ.biUnion (fun i => rangeFinset (ψ i))).card = m)).card : ℝ) ≤
              (2 * k : ℝ) ^ (2 * k) * (n : ℝ) ^ m := by
            exact_mod_cast card_tuples_union_eq (V := V) (n := n) 2 m
          have hp_le : p ^ (m - 1) ≤ Cc ^ (2 * k) / (n : ℝ) ^ (m - 1) := by
            rw [div_pow]
            gcongr
            calc
              c ^ (m - 1) ≤ Cc ^ (m - 1) := pow_le_pow_left₀ hc hc_le_Cc _
              _ ≤ Cc ^ (2 * k) := pow_le_pow_right₀ hCc1 (by omega)
          calc
            _ ≤ ((2 * k : ℝ) ^ (2 * k) * (n : ℝ) ^ m) * (Cc ^ (2 * k) / (n : ℝ) ^ (m - 1)) :=
              mul_le_mul hcnt hp_le (pow_nonneg hp0 _) (by positivity)
            _ = (2 * k : ℝ) ^ (2 * k) * Cc ^ (2 * k) * (n : ℝ) := by
              have hnp : (n : ℝ) ^ m = (n : ℝ) ^ (m - 1) * (n : ℝ) := by
                rw [← pow_succ]; congr 1; omega
              rw [hnp]
              have hne : (n : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hn_pos.ne'
              field_simp [hne]
        _ = (2 * k : ℝ) * ((2 * k : ℝ) ^ (2 * k)) * Cc ^ (2 * k) * (n : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : 2 * k + 1 - 1 = 2 * k := by omega
          rw [this]; push_cast; ring
    -- Count of Ov2 is ≤ (2*k) * (2*k)^(2*k) * n^(2*k - 1)
    have hOv2_card : (Ov2.card : ℝ) ≤ (2 * k : ℝ) * ((2 * k : ℝ) ^ (2 * k)) * (n : ℝ) ^ (2 * k - 1) := by
      have hU_le : ∀ ψ ∈ Ov2,
          (Finset.univ.biUnion (fun i : Fin 2 => rangeFinset (ψ i))).card ≤ 2 * k - 1 := by
        intro ψ hψ
        have hnd : ¬ Disjoint (rangeFinset (ψ 0)) (rangeFinset (ψ 1)) := (Finset.mem_filter.mp hψ).2
        have hUeq : (Finset.univ.biUnion (fun i : Fin 2 => rangeFinset (ψ i))) =
            rangeFinset (ψ 0) ∪ rangeFinset (ψ 1) := by ext x; simp [Fin.exists_fin_two]
        rw [hUeq]
        have h0 : (rangeFinset (ψ 0)).card = k := by
          rw [rangeFinset, Finset.card_image_of_injective _ (ψ 0).injective, Finset.card_univ]
        have h1 : (rangeFinset (ψ 1)).card = k := by
          rw [rangeFinset, Finset.card_image_of_injective _ (ψ 1).injective, Finset.card_univ]
        have hinter : 1 ≤ (rangeFinset (ψ 0) ∩ rangeFinset (ψ 1)).card := by
          rw [Finset.not_disjoint_iff] at hnd
          rcases hnd with ⟨w, hw0, hw1⟩
          exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hw0, hw1⟩⟩
        have hsum := Finset.card_union_add_card_inter (rangeFinset (ψ 0)) (rangeFinset (ψ 1))
        omega
      have hcard_nat : Ov2.card ≤ (2 * k) * (2 * k) ^ (2 * k) * n ^ (2 * k - 1) := by
        have hsub : Ov2 ⊆ (Finset.range (2 * k)).biUnion (fun m =>
            Finset.univ.filter (fun ψ : Fin 2 → (V ↪ Fin n) =>
              (Finset.univ.biUnion (fun i => rangeFinset (ψ i))).card = m)) := by
          intro ψ hψ
          rw [Finset.mem_biUnion]
          exact ⟨_, Finset.mem_range.mpr (by have := hU_le ψ hψ; omega),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        calc
          Ov2.card ≤ ∑ m ∈ Finset.range (2 * k),
              (Finset.univ.filter (fun ψ : Fin 2 → (V ↪ Fin n) =>
                (Finset.univ.biUnion (fun i => rangeFinset (ψ i))).card = m)).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          _ ≤ ∑ _m ∈ Finset.range (2 * k), (2 * k) ^ (2 * k) * n ^ (2 * k - 1) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm' : m ≤ 2 * k - 1 := by have := Finset.mem_range.mp hm; omega
            calc
              _ ≤ (2 * k) ^ (2 * k) * n ^ m := card_tuples_union_eq (V := V) (n := n) 2 m
              _ ≤ (2 * k) ^ (2 * k) * n ^ (2 * k - 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 hm')
          _ = (2 * k) * (2 * k) ^ (2 * k) * n ^ (2 * k - 1) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
      exact_mod_cast hcard_nat
    -- Injection S_ab → Ov2 × (V ↪ Fin n) × (V ↪ Fin n)
    let split : (Fin 4 → (V ↪ Fin n)) → (Fin 2 → (V ↪ Fin n)) × ((V ↪ Fin n) × (V ↪ Fin n)) :=
      fun φ => (fun j => if j = 0 then φ a else φ b, (φ i3, φ i4))
    have hsplit_inj : Function.Injective split := by
      intro φ1 φ2 hEq
      funext i
      have hi : i ∈ ({a, b, i3, i4} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · simpa [split] using congrFun (congrArg Prod.fst hEq) 0
      · simpa [split] using congrFun (congrArg Prod.fst hEq) 1
      · exact congrArg (fun p => p.2.1) hEq
      · exact congrArg (fun p => p.2.2) hEq
    have hsplit_maps : ∀ φ ∈ S_ab, split φ ∈ Ov2 ×ˢ (Finset.univ ×ˢ Finset.univ) := by
      intro φ hφ
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      simpa [split] using (Finset.mem_filter.mp hφ).2.1
    have hcard_emb : (Fintype.card (V ↪ Fin n) : ℝ) ≤ (n : ℝ) ^ k := by
      have hc : Fintype.card (V ↪ Fin n) ≤ n ^ k := by
        calc
          Fintype.card (V ↪ Fin n) ≤ Fintype.card (V → Fin n) :=
            Fintype.card_le_of_injective (fun f => (f : V → Fin n)) (fun _ _ h => DFunLike.ext' h)
          _ = n ^ k := by simp [k]
      exact_mod_cast hc
    -- Sum part A (q_ab term)
    have hsumA : (∑ φ ∈ S_ab, μ.real (goodSet (φ a) ∩ goodSet (φ b))) ≤
        (2 * k : ℝ) * ((2 * k : ℝ) ^ (2 * k)) * Cc ^ (2 * k) * (n : ℝ) ^ (2 * k + 1) := by
      have h1 : (∑ φ ∈ S_ab, μ.real (goodSet (φ a) ∩ goodSet (φ b))) ≤
          ∑ p ∈ Ov2 ×ˢ ((Finset.univ : Finset (V ↪ Fin n)) ×ˢ (Finset.univ : Finset (V ↪ Fin n))),
            μ.real (goodSet (p.1 0) ∩ goodSet (p.1 1)) := by
        have himg : (∑ φ ∈ S_ab, μ.real (goodSet (φ a) ∩ goodSet (φ b))) =
            ∑ p ∈ S_ab.image split, μ.real (goodSet (p.1 0) ∩ goodSet (p.1 1)) := by
          rw [Finset.sum_image (fun x _ y _ h => hsplit_inj h)]
          refine Finset.sum_congr rfl fun φ _ => by simp [split]
        rw [himg]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hsplit_maps) (fun _ _ _ => measureReal_nonneg)
      rw [Finset.sum_product] at h1
      dsimp only at h1
      simp_rw [Finset.sum_const, Finset.card_product, Finset.card_univ, nsmul_eq_mul] at h1
      have hpair_emb : ((Fintype.card (V ↪ Fin n) * Fintype.card (V ↪ Fin n) : ℕ) : ℝ) ≤
          (n : ℝ) ^ (2 * k) := by
        push_cast
        calc
          (Fintype.card (V ↪ Fin n) : ℝ) * (Fintype.card (V ↪ Fin n) : ℝ)
              ≤ (n : ℝ) ^ k * (n : ℝ) ^ k := mul_le_mul hcard_emb hcard_emb (by positivity) (by positivity)
          _ = (n : ℝ) ^ (2 * k) := by rw [← pow_add, two_mul]
      calc
        ∑ φ ∈ S_ab, μ.real (goodSet (φ a) ∩ goodSet (φ b))
            ≤ ∑ ψ ∈ Ov2, ((Fintype.card (V ↪ Fin n) * Fintype.card (V ↪ Fin n) : ℕ) : ℝ) *
                μ.real (goodSet (ψ 0) ∩ goodSet (ψ 1)) := h1
        _ = ((Fintype.card (V ↪ Fin n) * Fintype.card (V ↪ Fin n) : ℕ) : ℝ) *
              ∑ ψ ∈ Ov2, μ.real (goodSet (ψ 0) ∩ goodSet (ψ 1)) := by rw [← Finset.mul_sum]
        _ ≤ (n : ℝ) ^ (2 * k) * ((2 * k : ℝ) * ((2 * k : ℝ) ^ (2 * k)) * Cc ^ (2 * k) * (n : ℝ)) :=
          mul_le_mul hpair_emb hsum_qab (Finset.sum_nonneg fun _ _ => measureReal_nonneg) (by positivity)
        _ = (2 * k : ℝ) * ((2 * k : ℝ) ^ (2 * k)) * Cc ^ (2 * k) * (n : ℝ) ^ (2 * k + 1) := by
          rw [pow_succ]; ring
    -- Count of S_ab
    have hSab_card : (S_ab.card : ℝ) ≤
        (2 * k : ℝ) * ((2 * k : ℝ) ^ (2 * k)) * (n : ℝ) ^ (4 * k - 1) := by
      have hle : S_ab.card ≤ (Ov2 ×ˢ ((Finset.univ : Finset (V ↪ Fin n)) ×ˢ (Finset.univ : Finset (V ↪ Fin n)))).card := by
        calc
          S_ab.card = (S_ab.image split).card := (Finset.card_image_of_injective _ hsplit_inj).symm
          _ ≤ _ := Finset.card_le_card (Finset.image_subset_iff.mpr hsplit_maps)
      have hleR : (S_ab.card : ℝ) ≤ (Ov2.card : ℝ) * (Fintype.card (V ↪ Fin n) : ℝ) * (Fintype.card (V ↪ Fin n) : ℝ) := by
        have h1 : (S_ab.card : ℝ) ≤ ((Ov2.card * (Fintype.card (V ↪ Fin n) * Fintype.card (V ↪ Fin n)) : ℕ) : ℝ) := by
          exact_mod_cast (by simpa [Finset.card_product] using hle)
        push_cast at h1; linarith
      calc
        (S_ab.card : ℝ) ≤ ((2 * k : ℝ) * ((2 * k : ℝ) ^ (2 * k)) * (n : ℝ) ^ (2 * k - 1)) *
            ((n : ℝ) ^ k * (n : ℝ) ^ k) := by
          have h1 : (Fintype.card (V ↪ Fin n) : ℝ) * (Fintype.card (V ↪ Fin n) : ℝ) ≤
              (n : ℝ) ^ k * (n : ℝ) ^ k := mul_le_mul hcard_emb hcard_emb (by positivity) (by positivity)
          have h2 := mul_le_mul hOv2_card h1 (by positivity) (by positivity)
          linarith
        _ = (2 * k : ℝ) * ((2 * k : ℝ) ^ (2 * k)) * (n : ℝ) ^ (4 * k - 1) := by
          have hnp : (n : ℝ) ^ (2 * k - 1) * ((n : ℝ) ^ k * (n : ℝ) ^ k) = (n : ℝ) ^ (4 * k - 1) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [mul_assoc, hnp]
    -- Combine both sums over S_ab
    set K1a : ℝ := ((2 : ℝ) ^ (2 * s ^ 2 + 1)) ^ 2 + ((2 : ℝ) ^ (2 * s ^ 2)) ^ 2 * (2 : ℝ) ^ (s ^ 2 + 1)
    set K1b : ℝ := 2 * ((2 : ℝ) ^ (s ^ 2 + 1)) * (2 * ((2 : ℝ) ^ (s ^ 2)) ^ 2) + (2 : ℝ) ^ (s ^ 2 + 1)
    calc
      ∑ φ ∈ S_ab, |∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ|
          ≤ ∑ φ ∈ S_ab, (K1a * p * q₁ ^ 2 * μ.real (goodSet (φ a) ∩ goodSet (φ b)) +
              K1b * p * q₁ ^ 4) := Finset.sum_le_sum hpt1
      _ = K1a * p * q₁ ^ 2 * (∑ φ ∈ S_ab, μ.real (goodSet (φ a) ∩ goodSet (φ b))) +
          (S_ab.card : ℝ) * (K1b * p * q₁ ^ 4) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ C1a * (n : ℝ) ^ 2 + C1b * (n : ℝ) ^ 2 := by
        refine add_le_add ?_ ?_
        · have hpq2 : p * q₁ ^ 2 ≤ Cc ^ (2 * k) / (n : ℝ) ^ (2 * eT + 1) := by
            have h1 : p * q₁ ^ 2 ≤ p ^ (2 * eT + 1) := by
              calc
                p * q₁ ^ 2 ≤ p * (p ^ eT) ^ 2 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq1_nonneg hq1_le 2) hp0
                _ = p ^ (2 * eT + 1) := by rw [← pow_mul, ← pow_succ']; congr 1; ring
            calc
              p * q₁ ^ 2 ≤ p ^ (2 * eT + 1) := h1
              _ = c ^ (2 * eT + 1) / (n : ℝ) ^ (2 * eT + 1) := div_pow _ _ _
              _ ≤ Cc ^ (2 * k) / (n : ℝ) ^ (2 * eT + 1) := by
                gcongr
                calc
                  c ^ (2 * eT + 1) ≤ Cc ^ (2 * eT + 1) := pow_le_pow_left₀ hc hc_le_Cc _
                  _ ≤ Cc ^ (2 * k) := pow_le_pow_right₀ hCc1 (by omega)
          calc
            K1a * p * q₁ ^ 2 * (∑ φ ∈ S_ab, μ.real (goodSet (φ a) ∩ goodSet (φ b)))
                = K1a * (p * q₁ ^ 2 * (∑ φ ∈ S_ab, μ.real (goodSet (φ a) ∩ goodSet (φ b)))) := by ring
            _ ≤ K1a * ((Cc ^ (2 * k) / (n : ℝ) ^ (2 * eT + 1)) *
                  ((2 * k : ℝ) * ((2 * k : ℝ) ^ (2 * k)) * Cc ^ (2 * k) * (n : ℝ) ^ (2 * k + 1))) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul hpq2 hsumA (Finset.sum_nonneg fun _ _ => measureReal_nonneg) (by positivity))
                (by positivity)
            _ = C1a * (n : ℝ) ^ 2 := by
              have hnp : (n : ℝ) ^ (2 * k + 1) = (n : ℝ) ^ (2 * eT + 1) * (n : ℝ) ^ 2 := by
                rw [← pow_add]; congr 1; omega
              have hCcp : Cc ^ (2 * k) * Cc ^ (2 * k) = Cc ^ (4 * k) := by
                rw [← pow_add]; congr 1; omega
              rw [hnp]
              have hne : (n : ℝ) ^ (2 * eT + 1) ≠ 0 := pow_ne_zero _ hn_pos.ne'
              dsimp [C1a, K1a]
              field_simp [hne]
              linear_combination K1a * (2 * ↑k) * (2 * ↑k) ^ (2 * k) * (n : ℝ) ^ 2 * hCcp.symm
        · have hpq4 : p * q₁ ^ 4 ≤ Cc ^ (4 * k) / (n : ℝ) ^ (4 * eT + 1) := by
            have h1 : p * q₁ ^ 4 ≤ p ^ (4 * eT + 1) := by
              calc
                p * q₁ ^ 4 ≤ p * (p ^ eT) ^ 4 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq1_nonneg hq1_le 4) hp0
                _ = p ^ (4 * eT + 1) := by rw [← pow_mul, ← pow_succ']; congr 1; ring
            exact h1.trans (hCc_pow (4 * eT + 1) (by omega))
          calc
            (S_ab.card : ℝ) * (K1b * p * q₁ ^ 4)
                = K1b * ((S_ab.card : ℝ) * (p * q₁ ^ 4)) := by ring
            _ ≤ K1b * (((2 * k : ℝ) * ((2 * k : ℝ) ^ (2 * k)) * (n : ℝ) ^ (4 * k - 1)) *
                  (Cc ^ (4 * k) / (n : ℝ) ^ (4 * eT + 1))) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul hSab_card hpq4 (by positivity) (by positivity))
                (by positivity)
            _ = C1b * (n : ℝ) ^ 2 := by
              have hnp : (n : ℝ) ^ (4 * k - 1) = (n : ℝ) ^ (4 * eT + 1) * (n : ℝ) ^ 2 := by
                rw [← pow_add]; congr 1; omega
              rw [hnp]
              have hne : (n : ℝ) ^ (4 * eT + 1) ≠ 0 := pow_ne_zero _ hn_pos.ne'
              dsimp [C1b, K1b]
              field_simp [hne]
      _ = (C1a + C1b) * (n : ℝ) ^ 2 := by ring

  have hB1 : ∑ φ ∈ B1, ∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ ≤ 6 * (C1a + C1b) * (n : ℝ) ^ 2 := by
    let P_set (a b i3 i4 : Fin 4) : Finset (Fin 4 → (V ↪ Fin n)) :=
      Finset.univ.filter (fun φ =>
        ¬ Disjoint (rangeFinset (φ a)) (rangeFinset (φ b)) ∧
        Disjoint (rangeFinset (φ a)) (rangeFinset (φ i3)) ∧
        Disjoint (rangeFinset (φ a)) (rangeFinset (φ i4)) ∧
        Disjoint (rangeFinset (φ b)) (rangeFinset (φ i3)) ∧
        Disjoint (rangeFinset (φ b)) (rangeFinset (φ i4)) ∧
        Disjoint (rangeFinset (φ i3)) (rangeFinset (φ i4)))
    have hcov : B1 ⊆ P_set 0 1 2 3 ∪ P_set 0 2 1 3 ∪ P_set 0 3 1 2 ∪
        P_set 1 2 0 3 ∪ P_set 1 3 0 2 ∪ P_set 2 3 0 1 := by
      intro φ hφ
      have hcc3 : cc φ = 3 := (Finset.mem_filter.mp hφ).2
      obtain ⟨a, b, hab, hadj, huniq⟩ := cc_fin4_eq_three _ hcc3
      have hdisj_other : ∀ x y : Fin 4, x < y → (x ≠ a ∨ y ≠ b) →
          Disjoint (rangeFinset (φ x)) (rangeFinset (φ y)) := by
        intro x y hxy hne
        by_contra hnd
        have := huniq x y hxy ⟨hxy.ne, hnd⟩
        rcases hne with hx | hy
        · exact hx this.1
        · exact hy this.2
      fin_cases a <;> fin_cases b
      all_goals dsimp only at hab hadj hdisj_other ⊢
      all_goals try exact False.elim (by revert hab; decide)
      · -- (0, 1)
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2,
          hdisj_other 0 2 (by decide) (by decide), hdisj_other 0 3 (by decide) (by decide),
          hdisj_other 1 2 (by decide) (by decide), hdisj_other 1 3 (by decide) (by decide),
          hdisj_other 2 3 (by decide) (by decide)⟩
      · -- (0, 2)
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2,
          hdisj_other 0 1 (by decide) (by decide), hdisj_other 0 3 (by decide) (by decide),
          (hdisj_other 1 2 (by decide) (by decide)).symm, hdisj_other 2 3 (by decide) (by decide),
          hdisj_other 1 3 (by decide) (by decide)⟩
      · -- (0, 3)
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ ?_)))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2,
          hdisj_other 0 1 (by decide) (by decide), hdisj_other 0 2 (by decide) (by decide),
          (hdisj_other 1 3 (by decide) (by decide)).symm, (hdisj_other 2 3 (by decide) (by decide)).symm,
          hdisj_other 1 2 (by decide) (by decide)⟩
      · -- (1, 2)
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2,
          (hdisj_other 0 1 (by decide) (by decide)).symm, hdisj_other 1 3 (by decide) (by decide),
          (hdisj_other 0 2 (by decide) (by decide)).symm, hdisj_other 2 3 (by decide) (by decide),
          hdisj_other 0 3 (by decide) (by decide)⟩
      · -- (1, 3)
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2,
          (hdisj_other 0 1 (by decide) (by decide)).symm, hdisj_other 1 2 (by decide) (by decide),
          (hdisj_other 0 3 (by decide) (by decide)).symm, (hdisj_other 2 3 (by decide) (by decide)).symm,
          hdisj_other 0 2 (by decide) (by decide)⟩
      · -- (2, 3)
        refine Finset.mem_union_right _ ?_
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2,
          (hdisj_other 0 2 (by decide) (by decide)).symm, (hdisj_other 1 2 (by decide) (by decide)).symm,
          (hdisj_other 0 3 (by decide) (by decide)).symm, (hdisj_other 1 3 (by decide) (by decide)).symm,
          hdisj_other 0 1 (by decide) (by decide)⟩
    have hsum_union_le : ∀ (X Y : Finset (Fin 4 → (V ↪ Fin n)))
        (g : (Fin 4 → (V ↪ Fin n)) → ℝ), (∀ x, 0 ≤ g x) →
        ∑ x ∈ X ∪ Y, g x ≤ (∑ x ∈ X, g x) + (∑ x ∈ Y, g x) := by
      intro X Y g hg
      have h := Finset.sum_union_inter (s₁ := X) (s₂ := Y) (f := g)
      have h0 : 0 ≤ ∑ x ∈ X ∩ Y, g x := Finset.sum_nonneg fun x _ => hg x
      linarith
    have h1 := hB1_pair 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h2 := hB1_pair 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h3 := hB1_pair 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h4 := hB1_pair 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h5 := hB1_pair 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h6 := hB1_pair 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    let g : (Fin 4 → (V ↪ Fin n)) → ℝ := fun φ => |∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ|
    have hg : ∀ φ, 0 ≤ g φ := fun _ => abs_nonneg _
    calc
      ∑ φ ∈ B1, ∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ
          ≤ ∑ φ ∈ B1, g φ := Finset.sum_le_sum fun φ _ => le_abs_self _
      _ ≤ ∑ φ ∈ P_set 0 1 2 3 ∪ P_set 0 2 1 3 ∪ P_set 0 3 1 2 ∪
            P_set 1 2 0 3 ∪ P_set 1 3 0 2 ∪ P_set 2 3 0 1, g φ :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => hg _)
      _ ≤ (∑ φ ∈ P_set 0 1 2 3, g φ) + (∑ φ ∈ P_set 0 2 1 3, g φ) +
          (∑ φ ∈ P_set 0 3 1 2, g φ) + (∑ φ ∈ P_set 1 2 0 3, g φ) +
          (∑ φ ∈ P_set 1 3 0 2, g φ) + (∑ φ ∈ P_set 2 3 0 1, g φ) := by
        have u1 := hsum_union_le (P_set 0 1 2 3 ∪ P_set 0 2 1 3 ∪ P_set 0 3 1 2 ∪ P_set 1 2 0 3 ∪ P_set 1 3 0 2) (P_set 2 3 0 1) g hg
        have u2 := hsum_union_le (P_set 0 1 2 3 ∪ P_set 0 2 1 3 ∪ P_set 0 3 1 2 ∪ P_set 1 2 0 3) (P_set 1 3 0 2) g hg
        have u3 := hsum_union_le (P_set 0 1 2 3 ∪ P_set 0 2 1 3 ∪ P_set 0 3 1 2) (P_set 1 2 0 3) g hg
        have u4 := hsum_union_le (P_set 0 1 2 3 ∪ P_set 0 2 1 3) (P_set 0 3 1 2) g hg
        have u5 := hsum_union_le (P_set 0 1 2 3) (P_set 0 2 1 3) g hg
        linarith
      _ ≤ 6 * (C1a + C1b) * (n : ℝ) ^ 2 := by linarith

  -- ===== BUCKET 2: At most 2 connected components (cc ≤ 2) =====
  have hB2 : ∑ φ ∈ B2, ∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ ≤ C2 * (n : ℝ) ^ 2 := by
    have hpt2 : ∀ φ ∈ B2,
        ∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ ≤
          16 * Cc ^ (4 * k) * (n : ℝ) ^ 2 /
            (n : ℝ) ^ (Finset.univ.biUnion (fun i => rangeFinset (φ i))).card := by
      intro φ hφ
      have hcc2 : cc φ ≤ 2 := (Finset.mem_filter.mp hφ).2
      rw [hexpand_Y φ]
      have htermJ : ∀ J : Finset (Fin 4),
          (-q₁) ^ (4 - J.card) * μ.real (⋂ i ∈ J, goodSet (φ i)) ≤
            Cc ^ (4 * k) * (n : ℝ) ^ 2 /
              (n : ℝ) ^ (Finset.univ.biUnion (fun i => rangeFinset (φ i))).card := by
        intro J
        set U := Finset.univ.biUnion (fun i => rangeFinset (φ i))
        set UJ := J.biUnion (fun i => rangeFinset (φ i))
        set EJ := J.biUnion (fun i => presentEdges T (φ i))
        set cJ := Fintype.card ((overlapGraph (fun i => rangeFinset (φ i))).induce (J : Set (Fin 4))).ConnectedComponent
        -- Step 1: μ.real (⋂ i ∈ J, goodSet (φ i)) ≤ p ^ (UJ.card - cJ)
        have hmeasJ : μ.real (⋂ i ∈ J, goodSet (φ i)) ≤ p ^ (UJ.card - cJ) := by
          have hsub : (⋂ i ∈ J, goodSet (φ i)) ⊆
              {ω | (∀ ed ∈ EJ, ε_n ed ω = true) ∧ (∀ ed ∈ (∅ : Finset (Edge n)), ε_n ed ω = false)} := by
            intro ω hω
            simp only [Set.mem_iInter] at hω
            refine ⟨fun ed hed => ?_, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
            rw [Finset.mem_biUnion] at hed
            rcases hed with ⟨i, hi, hedi⟩
            exact (hω i hi).1 ed hedi
          have hm := measureReal_mono (μ := μ) hsub
          have hc := meas_cylinder μ hp0 hp1.le ε_n hmeas hindep hbern EJ ∅ (Finset.disjoint_empty_right _)
          simp only [Finset.card_empty, pow_zero, mul_one] at hc
          have hedge := edges_ge_verts_sub_cc T hTree φ J
          change UJ.card ≤ EJ.card + cJ at hedge
          calc
            μ.real (⋂ i ∈ J, goodSet (φ i)) ≤ p ^ EJ.card := by linarith
            _ ≤ p ^ (UJ.card - cJ) := pow_le_pow_of_le_one hp0 hp1.le (by omega)
        -- Step 2: potential bound U.card ≤ (UJ.card - cJ) + (4 - J.card) * eT + 2
        have hpot := potential_bound hk1 (fun i => rangeFinset (φ i))
          (fun i => by rw [rangeFinset, Finset.card_image_of_injective _ (φ i).injective, Finset.card_univ]) J
        have hcJ_le : cJ ≤ UJ.card := by
          let G_J := (overlapGraph (fun i => rangeFinset (φ i))).induce (J : Set (Fin 4))
          have hrep : ∀ C : G_J.ConnectedComponent, ∃ a : (J : Set (Fin 4)), G_J.connectedComponentMk a = C :=
            fun C => Quot.exists_rep C
          have hdisj_cc : Function.Injective (fun C : G_J.ConnectedComponent =>
              (⟨(φ (Classical.choose (hrep C)).1) o,
                Finset.mem_biUnion.mpr ⟨_, (Classical.choose (hrep C)).2,
                  Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩ : UJ)) := by
            intro C1 C2 hEq
            set a1 := Classical.choose (hrep C1)
            set a2 := Classical.choose (hrep C2)
            have ha1 : G_J.connectedComponentMk a1 = C1 := Classical.choose_spec (hrep C1)
            have ha2 : G_J.connectedComponentMk a2 = C2 := Classical.choose_spec (hrep C2)
            have hval : φ a1.1 o = φ a2.1 o := congrArg Subtype.val hEq
            rw [← ha1, ← ha2]
            by_cases h12 : a1 = a2
            · exact congrArg G_J.connectedComponentMk h12
            · have hne : a1.1 ≠ a2.1 := fun h => h12 (Subtype.ext h)
              have hnd : ¬ Disjoint (rangeFinset (φ a1.1)) (rangeFinset (φ a2.1)) :=
                Finset.not_disjoint_iff.mpr ⟨φ a1.1 o,
                  Finset.mem_image_of_mem _ (Finset.mem_univ _),
                  by rw [hval]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
              exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ⟨hne, hnd⟩)
          have hcard := Fintype.card_le_of_injective _ hdisj_cc
          simpa using hcard
        set a := (UJ.card - cJ) + (4 - J.card) * eT
        have ha_le : a ≤ 4 * k := by
          have hUJ : UJ.card ≤ J.card * k := by
            calc
              UJ.card ≤ ∑ i ∈ J, (rangeFinset (φ i)).card := Finset.card_biUnion_le
              _ = J.card * k := by
                rw [Finset.sum_congr rfl fun i _ => by
                  rw [rangeFinset, Finset.card_image_of_injective _ (φ i).injective, Finset.card_univ],
                  Finset.sum_const, smul_eq_mul]
          have hJ4 : J.card ≤ 4 := by simpa using Finset.card_le_univ J
          have : (4 - J.card) * eT ≤ (4 - J.card) * k := Nat.mul_le_mul_left _ (by omega)
          have : J.card * k + (4 - J.card) * k = 4 * k := by rw [← add_mul]; congr 1; omega
          omega
        have hU_le_a2 : U.card ≤ a + 2 := by
          have hke : k - 1 = eT := by omega
          rw [hke] at hpot
          change U.card + cJ ≤ UJ.card + (4 - J.card) * eT + cc φ at hpot
          omega
        have hterm_abs : (-q₁) ^ (4 - J.card) * μ.real (⋂ i ∈ J, goodSet (φ i)) ≤ p ^ a := by
          calc
            (-q₁) ^ (4 - J.card) * μ.real (⋂ i ∈ J, goodSet (φ i))
                ≤ |(-q₁) ^ (4 - J.card) * μ.real (⋂ i ∈ J, goodSet (φ i))| := le_abs_self _
            _ = q₁ ^ (4 - J.card) * μ.real (⋂ i ∈ J, goodSet (φ i)) := by
              rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg hq1_nonneg,
                abs_of_nonneg measureReal_nonneg]
            _ ≤ (p ^ eT) ^ (4 - J.card) * p ^ (UJ.card - cJ) :=
              mul_le_mul (pow_le_pow_left₀ hq1_nonneg hq1_le _) hmeasJ
                measureReal_nonneg (pow_nonneg (pow_nonneg hp0 _) _)
            _ = p ^ a := by rw [← pow_mul, ← pow_add]; congr 1; ring
        calc
          (-q₁) ^ (4 - J.card) * μ.real (⋂ i ∈ J, goodSet (φ i)) ≤ p ^ a := hterm_abs
          _ ≤ Cc ^ (4 * k) / (n : ℝ) ^ a := hCc_pow a ha_le
          _ ≤ Cc ^ (4 * k) * (n : ℝ) ^ 2 / (n : ℝ) ^ U.card := by
            rw [div_le_div_iff₀ (pow_pos hn_pos a) (pow_pos hn_pos U.card)]
            have hpow_le : (n : ℝ) ^ U.card ≤ (n : ℝ) ^ (a + 2) :=
              pow_le_pow_right₀ (by exact_mod_cast hn1) hU_le_a2
            rw [pow_add] at hpow_le
            have := mul_le_mul_of_nonneg_left hpow_le (pow_nonneg (by linarith : (0 : ℝ) ≤ Cc) (4 * k))
            linarith
      calc
        ∑ J : Finset (Fin 4), (-q₁) ^ (4 - J.card) * μ.real (⋂ i ∈ J, goodSet (φ i))
            ≤ ∑ _J : Finset (Fin 4),
              Cc ^ (4 * k) * (n : ℝ) ^ 2 /
                (n : ℝ) ^ (Finset.univ.biUnion (fun i => rangeFinset (φ i))).card :=
          Finset.sum_le_sum fun J _ => htermJ J
        _ = 16 * Cc ^ (4 * k) * (n : ℝ) ^ 2 /
              (n : ℝ) ^ (Finset.univ.biUnion (fun i => rangeFinset (φ i))).card := by
          rw [Finset.sum_const, Finset.card_univ]
          have h16 : Fintype.card (Finset (Fin 4)) = 16 := by decide
          rw [h16, nsmul_eq_mul]; push_cast; ring
    -- Group B2 by m = |U| ∈ {0, ..., 4k}
    have hU_le4k : ∀ φ : Fin 4 → (V ↪ Fin n),
        (Finset.univ.biUnion (fun i => rangeFinset (φ i))).card < 4 * k + 1 := by
      intro φ
      have h1 : (Finset.univ.biUnion (fun i => rangeFinset (φ i))).card ≤ 4 * k := by
        calc
          _ ≤ ∑ i : Fin 4, (rangeFinset (φ i)).card := Finset.card_biUnion_le
          _ = 4 * k := by
            rw [Finset.sum_congr rfl fun i _ => by
              rw [rangeFinset, Finset.card_image_of_injective _ (φ i).injective, Finset.card_univ],
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    calc
      ∑ φ ∈ B2, ∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ
          ≤ ∑ m ∈ Finset.range (4 * k + 1),
            ∑ φ ∈ Finset.univ.filter (fun φ : Fin 4 → (V ↪ Fin n) =>
              (Finset.univ.biUnion (fun i => rangeFinset (φ i))).card = m),
              16 * Cc ^ (4 * k) * (n : ℝ) ^ 2 / (n : ℝ) ^ m := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun φ : Fin 4 → (V ↪ Fin n) => (Finset.univ.biUnion (fun i => rangeFinset (φ i))).card)
          (t := Finset.range (4 * k + 1))
          (fun φ _ => Finset.mem_range.mpr (hU_le4k φ))]
        refine Finset.sum_le_sum fun m _ => ?_
        calc
          ∑ φ ∈ B2.filter (fun φ => (Finset.univ.biUnion (fun i => rangeFinset (φ i))).card = m),
              ∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ
            ≤ ∑ φ ∈ B2.filter (fun φ => (Finset.univ.biUnion (fun i => rangeFinset (φ i))).card = m),
                16 * Cc ^ (4 * k) * (n : ℝ) ^ 2 / (n : ℝ) ^ m := by
              refine Finset.sum_le_sum fun φ hφ => ?_
              have hφ' := Finset.mem_filter.mp hφ
              rw [← hφ'.2]
              exact hpt2 φ hφ'.1
          _ ≤ ∑ φ ∈ Finset.univ.filter (fun φ : Fin 4 → (V ↪ Fin n) =>
                (Finset.univ.biUnion (fun i => rangeFinset (φ i))).card = m),
                16 * Cc ^ (4 * k) * (n : ℝ) ^ 2 / (n : ℝ) ^ m :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (Finset.subset_univ _))
                (fun _ _ _ => by positivity)
      _ ≤ ∑ _m ∈ Finset.range (4 * k + 1),
            16 * ((4 * k : ℝ) ^ (4 * k)) * Cc ^ (4 * k) * (n : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcnt : ((Finset.univ.filter (fun φ : Fin 4 → (V ↪ Fin n) =>
            (Finset.univ.biUnion (fun i => rangeFinset (φ i))).card = m)).card : ℝ) ≤
            (4 * k : ℝ) ^ (4 * k) * (n : ℝ) ^ m := by
          exact_mod_cast card_tuples_union_eq (V := V) (n := n) 4 m
        calc
          _ ≤ ((4 * k : ℝ) ^ (4 * k) * (n : ℝ) ^ m) * (16 * Cc ^ (4 * k) * (n : ℝ) ^ 2 / (n : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_right hcnt (by positivity)
          _ = 16 * ((4 * k : ℝ) ^ (4 * k)) * Cc ^ (4 * k) * (n : ℝ) ^ 2 := by
            have hne : (n : ℝ) ^ m ≠ 0 := pow_ne_zero _ hn_pos.ne'
            field_simp [hne]
      _ = C2 * (n : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp [C2]; push_cast; ring

  -- Combine all 3 buckets and scale by (1 / (n * A))^4 ≤ 1 / n^4
  have hsum_nonneg : 0 ≤ ∑ φ : Fin 4 → (V ↪ Fin n), ∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ := by
    rw [← integral_finsetSum _ (fun φ _ => hY_prod_int φ)]
    refine integral_nonneg fun ω => ?_
    have hpow : (∑ φ : V ↪ Fin n, Y φ ω) ^ 4 =
        ∑ φ : Fin 4 → (V ↪ Fin n), ∏ i : Fin 4, Y (φ i) ω := by
      have : (∑ φ : V ↪ Fin n, Y φ ω) ^ 4 = ∏ _i : Fin 4, ∑ φ : V ↪ Fin n, Y φ ω := by simp
      rw [this, Fintype.prod_sum]
    rw [← hpow]
    exact even_iff_two_dvd.mpr ⟨2, rfl⟩ |>.pow_nonneg _
  have hsum_le : ∑ φ : Fin 4 → (V ↪ Fin n), ∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ ≤
      (C0 + 6 * (C1a + C1b) + C2) * (n : ℝ) ^ 2 := by
    rw [hpart]; linarith
  calc
    (1 / ((n : ℝ) * (A_card : ℝ))) ^ 4 *
        ∑ φ : Fin 4 → (V ↪ Fin n), ∫ ω, (∏ i : Fin 4, Y (φ i) ω) ∂μ
        ≤ (1 / (n : ℝ) ^ 4) * ((C0 + 6 * (C1a + C1b) + C2) * (n : ℝ) ^ 2) :=
      mul_le_mul hscale hsum_le hsum_nonneg (by positivity)
    _ = (C0 + 6 * (C1a + C1b) + C2) / (n : ℝ) ^ 2 := by
      have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp [hne]

end TreeSetup

end Mo126139Proof

/-! ## Section 8: Main theorem via Markov + First Borel-Cantelli -/

theorem OMA.solution : type_of% @OMA.S_mo_126139.main := by
  intro Ω _ μ _ c hc ε hmeas hindep hbern r V _ T o hTree hgen
  open OMA.S_mo_126139 in
  obtain ⟨C, hC0, h4th⟩ := Mo126139Proof.fourth_moment_bound T o r μ hc hTree hgen
  let M : ℕ → Ω → ℝ := fun n ω =>
    OMA.S_mo_126139.empiricalCount (OMA.S_mo_126139.graphOfEdges (fun ed => ε n ed ω)) r T o
  let E : ℕ → ℝ := fun n => ∫ ω', M n ω' ∂μ
  let N₀ : ℕ := max 1 (Nat.ceil (2 * c))
  -- For each m : ℕ, apply Markov + Borel-Cantelli with δ = 1 / (m + 1)
  have hae_each : ∀ m : ℕ, ∀ᵐ ω ∂μ,
      ∀ᶠ n in Filter.atTop, |M n ω - E n| < 1 / ((m : ℝ) + 1) := by
    intro m
    set δ : ℝ := 1 / ((m : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    let A : ℕ → Set Ω := fun n => {ω | δ ≤ |M n ω - E n|}
    have hμA_le : ∀ n : ℕ, N₀ ≤ n → μ (A n) ≤ ENNReal.ofReal ((C / δ ^ 4) / (n : ℝ) ^ 2) := by
      intro n hn
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have h2c : 2 * c ≤ (n : ℝ) := by
        calc
          2 * c ≤ (Nat.ceil (2 * c) : ℝ) := Nat.le_ceil _
          _ ≤ (N₀ : ℝ) := by exact_mod_cast le_max_right 1 (Nat.ceil (2 * c))
          _ ≤ (n : ℝ) := by exact_mod_cast hn
      have hcn : c ≤ (n : ℝ) := by linarith
      have h4 := h4th n (ε n) hn1 h2c (hmeas n) (hindep n (by omega) hcn) (hbern n (by omega) hcn)
      -- Integrability of (M n ω - E n)^4
      have hM_int : Integrable (fun ω => (M n ω - E n) ^ 4) μ := by
        have hM_meas : Measurable (M n) := by
          have hrew : M n = fun ω =>
              (1 / ((n : ℝ) * ((Mo126139Proof.rootedAutFinset T o).card : ℝ))) *
                ∑ φ : V ↪ Fin n, if Mo126139Proof.Good T o r (fun ed => ε n ed ω) φ then (1 : ℝ) else 0 := by
            ext ω
            exact Mo126139Proof.empiricalCount_eq_sum_good T o r hTree hgen (fun ed => ε n ed ω)
          rw [hrew]
          refine Measurable.const_mul ?_ _
          refine Finset.measurable_sum _ fun φ _ => ?_
          have hms := Mo126139Proof.measurableSet_cylinder (ε n) (hmeas n)
            (Mo126139Proof.presentEdges T φ) (Mo126139Proof.absentEdges T o r φ)
          exact measurable_const.ite hms measurable_const
        have hM_bdd : ∀ ω, |M n ω| ≤ 1 := by
          intro ω
          dsimp [M, OMA.S_mo_126139.empiricalCount]
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [abs_mul, abs_of_nonneg (by positivity)]
          have hsum_nonneg : 0 ≤ ∑ v : Fin n,
              (letI := Classical.decPred (fun v : Fin n =>
                OMA.S_mo_126139.IsRootedBallIso (OMA.S_mo_126139.graphOfEdges (fun ed => ε n ed ω)) v r T o)
              if OMA.S_mo_126139.IsRootedBallIso (OMA.S_mo_126139.graphOfEdges (fun ed => ε n ed ω)) v r T o then (1 : ℝ) else 0) := by
            refine Finset.sum_nonneg fun v _ => ?_; split_ifs <;> norm_num
          have hsum_le : (∑ v : Fin n,
              (letI := Classical.decPred (fun v : Fin n =>
                OMA.S_mo_126139.IsRootedBallIso (OMA.S_mo_126139.graphOfEdges (fun ed => ε n ed ω)) v r T o)
              if OMA.S_mo_126139.IsRootedBallIso (OMA.S_mo_126139.graphOfEdges (fun ed => ε n ed ω)) v r T o then (1 : ℝ) else 0)) ≤ (n : ℝ) := by
            calc
              _ ≤ ∑ _v : Fin n, (1 : ℝ) := Finset.sum_le_sum fun v _ => by split_ifs <;> norm_num
              _ = (n : ℝ) := by simp
          rw [abs_of_nonneg hsum_nonneg]
          calc
            1 / (n : ℝ) * _ ≤ 1 / (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = 1 := one_div_mul_cancel hn_pos.ne'
        refine Integrable.of_bound ((hM_meas.sub measurable_const).pow_const 4).aestronglyMeasurable
          ((1 + |E n|) ^ 4) (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
        calc
          |M n ω - E n| ≤ |M n ω| + |E n| := abs_sub _ _
          _ ≤ 1 + |E n| := by linarith [hM_bdd ω]
      have hsub : A n ⊆ {ω | δ ^ 4 ≤ (M n ω - E n) ^ 4} := by
        intro ω hω
        have h1 : δ ^ 4 ≤ |M n ω - E n| ^ 4 := pow_le_pow_left₀ hδ_pos.le hω 4
        have h2 : |M n ω - E n| ^ 4 = (M n ω - E n) ^ 4 := by
          have : (4 : ℕ) = 2 * 2 := rfl
          rw [this, pow_mul, pow_mul, sq_abs]
        exact h1.trans_eq h2
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun ω => even_iff_two_dvd.mpr ⟨2, rfl⟩ |>.pow_nonneg (M n ω - E n))
        hM_int (δ ^ 4)
      have hreal_le : μ.real (A n) ≤ (C / δ ^ 4) / (n : ℝ) ^ 2 := by
        have h1 : δ ^ 4 * μ.real (A n) ≤ C / (n : ℝ) ^ 2 := by
          calc
            δ ^ 4 * μ.real (A n) ≤ δ ^ 4 * μ.real {ω | δ ^ 4 ≤ (M n ω - E n) ^ 4} :=
              mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub) (by positivity)
            _ ≤ ∫ ω, (M n ω - E n) ^ 4 ∂μ := hmarkov
            _ ≤ C / (n : ℝ) ^ 2 := h4
        rw [div_div, le_div_iff₀ (by positivity)]
        have h2 : μ.real (A n) * (δ ^ 4 * (n : ℝ) ^ 2) = (δ ^ 4 * μ.real (A n)) * (n : ℝ) ^ 2 := by ring
        rw [h2]
        have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
        rwa [le_div_iff₀ hn2_pos] at h1
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (A n))]
      exact ENNReal.ofReal_le_ofReal hreal_le
    -- Summability of ∑' n, μ (A n)
    have htsum_ne_top : (∑' n : ℕ, μ (A n)) ≠ ⊤ := by
      have hsum_real : Summable (fun n : ℕ => (C / δ ^ 4) / (n : ℝ) ^ 2) := by
        have h2 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
          Real.summable_one_div_nat_pow.mpr (by norm_num)
        have hEq : (fun n : ℕ => (C / δ ^ 4) / (n : ℝ) ^ 2) =
            fun n : ℕ => (C / δ ^ 4) * (1 / (n : ℝ) ^ 2) := by
          ext n; ring
        rw [hEq]
        exact h2.mul_left (C / δ ^ 4)
      let g : ℕ → ENNReal := fun n =>
        if n < N₀ then μ (A n) else ENNReal.ofReal ((C / δ ^ 4) / (n : ℝ) ^ 2)
      have hle_g : ∀ n, μ (A n) ≤ g n := by
        intro n
        dsimp [g]
        split_ifs with h
        · exact le_rfl
        · exact hμA_le n (by omega)
      have hg_ne_top : (∑' n : ℕ, g n) ≠ ⊤ := by
        have hsplit : (∑' n : ℕ, g n) ≤
            (∑ n ∈ Finset.range N₀, μ (A n)) + ∑' n : ℕ, ENNReal.ofReal ((C / δ ^ 4) / (n : ℝ) ^ 2) := by
          have h1 : ∀ n, g n ≤ (if n < N₀ then μ (A n) else 0) +
              ENNReal.ofReal ((C / δ ^ 4) / (n : ℝ) ^ 2) := by
            intro n; dsimp [g]; split_ifs <;> simp
          calc
            (∑' n : ℕ, g n) ≤ ∑' n : ℕ, ((if n < N₀ then μ (A n) else 0) +
                ENNReal.ofReal ((C / δ ^ 4) / (n : ℝ) ^ 2)) := ENNReal.tsum_le_tsum h1
            _ = (∑' n : ℕ, if n < N₀ then μ (A n) else 0) +
                ∑' n : ℕ, ENNReal.ofReal ((C / δ ^ 4) / (n : ℝ) ^ 2) := ENNReal.tsum_add
            _ = (∑ n ∈ Finset.range N₀, μ (A n)) +
                ∑' n : ℕ, ENNReal.ofReal ((C / δ ^ 4) / (n : ℝ) ^ 2) := by
              congr 1
              rw [tsum_eq_sum (s := Finset.range N₀)]
              · refine Finset.sum_congr rfl fun n hn => by simp [Finset.mem_range.mp hn]
              · intro n hn; simp [Finset.mem_range.not.mp hn]
        refine ne_top_of_le_ne_top ?_ hsplit
        refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
        · exact ENNReal.sum_ne_top.mpr fun n _ => measure_ne_top μ _
        · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_real]
          exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hg_ne_top (ENNReal.tsum_le_tsum hle_g)
    have hbc := MeasureTheory.measure_limsup_atTop_eq_zero htsum_ne_top
    have hae : ∀ᵐ ω ∂μ, ω ∉ Filter.limsup A Filter.atTop := by
      rw [ae_iff]
      simpa using hbc
    filter_upwards [hae] with ω hω
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      not_forall, not_exists] at hω
    rcases hω with ⟨N, hN⟩
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hnot : ω ∉ A n := hN n hn
    simpa [A] using hnot
  filter_upwards [ae_all_iff.mpr hae_each] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε_tol hε_tol
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε_tol
  rcases (Filter.eventually_atTop.mp (hω m)) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_abs]
  exact (hN n hn).trans hm
