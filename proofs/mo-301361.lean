import OMAStatements.S_mo_301361

/-
Crux. For every finite linearly ordered vertex type V, every simple graph T on V,
and every root o : V, suppose T has exactly |V| − 1 edges. Form the integer
incidence matrix with rows V other than o, columns the edges of T, and entries
+1 at the greater endpoint and −1 at the lesser endpoint. For every bijection
between its row and column index types, the resulting square matrix has a
determinant of absolute value 1 if T is a spanning tree on V, and 0 otherwise.
The proof uses the stronger description of the image of the incidence map
over any nontrivial commutative ring: it is surjective exactly when T is connected.
-/

open scoped BigOperators
open OMA.S_mo_301361

namespace OMA.Mo301361

noncomputable section

open SimpleGraph

variable {V : Type*} [LinearOrder V]
variable {R : Type*} [CommRing R]

private def low : Sym2 V → V :=
  Sym2.lift ⟨min, min_comm⟩

private def high : Sym2 V → V :=
  Sym2.lift ⟨max, max_comm⟩

private theorem low_mk (u v : V) : low s(u, v) = min u v := rfl
private theorem high_mk (u v : V) : high s(u, v) = max u v := rfl

private def delta (o v : V) (w : {w : V // w ≠ o}) : R :=
  if w.val = v then 1 else 0

private theorem delta_root (o : V) : delta (R := R) o o = 0 := by
  ext w
  simp [delta, w.property]

private theorem delta_other (o : V) (v : {w : V // w ≠ o}) :
    delta (R := R) o v.val = Pi.single v 1 := by
  classical
  ext w
  by_cases h : w = v
  · subst w
    simp [delta]
  · have h' : w.val ≠ v.val := fun hv => h (Subtype.ext hv)
    simp [delta, h, h', Pi.single_eq_of_ne]

private def incidence (G : SimpleGraph V) (o : V) :
    Matrix {v : V // v ≠ o} G.edgeSet R :=
  fun v e => delta o (high e.val) v - delta o (low e.val) v

private theorem incidence_single (G : SimpleGraph V) [Fintype G.edgeSet] (o : V)
    (e : G.edgeSet) :
    (incidence (R := R) G o).mulVecLin (Pi.single e 1) =
      delta o (high e.val) - delta o (low e.val) := by
  classical
  ext v
  simp [incidence]

private theorem delta_sub_mem_range {G : SimpleGraph V} [Fintype G.edgeSet] (o : V)
    {u v : V} (h : G.Adj u v) :
    delta (R := R) o v - delta o u ∈ LinearMap.range (incidence G o).mulVecLin := by
  classical
  let e : G.edgeSet := ⟨s(u, v), h⟩
  have he : delta (R := R) o (high e.val) - delta o (low e.val) ∈
      LinearMap.range (incidence G o).mulVecLin :=
    ⟨Pi.single e 1, incidence_single G o e⟩
  change delta o (high s(u, v)) - delta o (low s(u, v)) ∈ _ at he
  rw [high_mk, low_mk] at he
  rcases le_total u v with huv | hvu
  · simpa [max_eq_right huv, min_eq_left huv] using he
  · rw [max_eq_left hvu, min_eq_right hvu] at he
    simpa using Submodule.neg_mem _ he

private theorem walk_delta_mem_range {G : SimpleGraph V} [Fintype G.edgeSet] (o : V)
    {u v : V} (p : G.Walk u v) :
    delta (R := R) o v - delta o u ∈ LinearMap.range (incidence G o).mulVecLin := by
  induction p with
  | nil => simp
  | @cons u v w h _ ih =>
    convert Submodule.add_mem _ ih (delta_sub_mem_range o h) using 1
    abel

variable [Fintype V]

private theorem incidence_surjective {G : SimpleGraph V} [Fintype G.edgeSet] (o : V)
    (h : G.Connected) : Function.Surjective (incidence (R := R) G o).mulVecLin := by
  classical
  rw [← LinearMap.range_eq_top]
  apply top_unique
  intro x _
  have hx : x = ∑ v : {v : V // v ≠ o}, x v • delta o v.val := by
    ext w
    simp only [Finset.sum_apply, Pi.smul_apply, delta_other, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  rw [hx]
  apply Submodule.sum_mem
  intro v _
  apply Submodule.smul_mem
  obtain ⟨p⟩ := h o v.val
  simpa [delta_root] using walk_delta_mem_range (R := R) o p

private theorem incidence_connected {G : SimpleGraph V} [Fintype G.edgeSet] (o : V)
    [Nontrivial R] (hs : Function.Surjective (incidence (R := R) G o).mulVecLin) :
    G.Connected := by
  classical
  refine G.connected_iff_exists_forall_reachable.mpr ⟨o, ?_⟩
  intro w
  by_contra hw
  let cut : {v : V // v ≠ o} → R := fun v => if G.Reachable o v.val then 0 else 1
  have hcut (v : V) :
      (∑ u : {a : V // a ≠ o}, cut u * delta o v u) =
        if G.Reachable o v then 0 else 1 := by
    by_cases hov : v = o
    · subst v
      rw [delta_root]
      simp [Reachable.rfl]
    · change (∑ u, cut u * delta o (⟨v, hov⟩ : {a : V // a ≠ o}).val u) = _
      rw [delta_other]
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, cut]
  have hcol (e : G.edgeSet) : ∑ v, cut v * incidence G o v e = 0 := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : G.Adj a b := he
      have hreach : G.Reachable o a ↔ G.Reachable o b :=
        ⟨fun hr => hr.trans hab.reachable, fun hr => hr.trans hab.symm.reachable⟩
      change (∑ v, cut v * (delta o (high s(a, b)) v - delta o (low s(a, b)) v)) = _
      simp only [mul_sub, Finset.sum_sub_distrib, hcut, high_mk, low_mk]
      rcases le_total a b with h | h
      · simp [max_eq_right h, min_eq_left h, hreach]
      · simp [max_eq_left h, min_eq_right h, hreach]
  obtain ⟨x, hx⟩ := hs (delta o w)
  have hzero : (∑ v, cut v * (incidence G o).mulVecLin x v) = 0 := by
    change (∑ v, cut v * ∑ e, incidence G o v e * x e) = _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e _
    calc
      ∑ v, cut v * (incidence G o v e * x e) =
          (∑ v, cut v * incidence G o v e) * x e := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ => (mul_assoc _ _ _).symm
      _ = 0 := by rw [hcol, zero_mul]
  rw [hx, hcut, if_neg hw] at hzero
  exact one_ne_zero hzero

private theorem reindexed_incidence_surjective_iff (T : SimpleGraph V)
    [Fintype T.edgeSet] (o : V) (e : {v : V // v ≠ o} ≃ T.edgeSet) :
    Function.Surjective ((incidence (R := R) T o).submatrix id e).mulVecLin ↔
    Function.Surjective (incidence (R := R) T o).mulVecLin := by
  rw [Matrix.mulVecLin_submatrix]
  change Function.Surjective (fun x => (incidence (R := R) T o).mulVecLin (x ∘ e.symm)) ↔ _
  exact Function.Surjective.of_comp_iff (incidence (R := R) T o).mulVecLin
    (LinearEquiv.funCongrLeft R R e.symm).surjective

private theorem root_card (o : V) : Fintype.card {v : V // v ≠ o} + 1 = Fintype.card V := by
  classical
  have h : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
  rw [Fintype.card_subtype_compl (fun v : V => v = o), Fintype.card_subtype_eq]
  omega

private theorem incidence_det (T : SimpleGraph V) [Fintype T.edgeSet] (o : V)
    [Decidable T.IsTree]
    (e : {v : V // v ≠ o} ≃ T.edgeSet) :
    (((incidence (R := ℤ) T o).submatrix id e).det).natAbs =
      if T.IsTree then 1 else 0 := by
  classical
  have htree : T.IsTree ↔ T.Connected := by
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, ← Fintype.card_congr e, root_card o]
    simp
  let A := (incidence (R := ℤ) T o).submatrix id e
  change A.det.natAbs = _
  by_cases h : T.Connected
  · rw [if_pos (htree.mpr h), ← Int.isUnit_iff_natAbs_eq, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_surjective_iff_isUnit]
    exact (reindexed_incidence_surjective_iff T o e).mpr (incidence_surjective o h)
  · rw [if_neg (fun ht => h (htree.mp ht)), Int.natAbs_eq_zero]
    by_contra hn
    have ha : A.map (Int.castRingHom ℚ) = (incidence (R := ℚ) T o).submatrix id e := by
      ext i j
      simp only [A, Matrix.map_apply, Matrix.submatrix_apply, incidence, map_sub, delta]
      split <;> split <;> simp
    have hq : ((incidence (R := ℚ) T o).submatrix id e).det ≠ 0 := by
      rw [← ha]
      change ((Int.castRingHom ℚ).mapMatrix A).det ≠ 0
      rw [← (Int.castRingHom ℚ).map_det A]
      change (A.det : ℚ) ≠ 0
      exact_mod_cast hn
    have hs : Function.Surjective ((incidence (R := ℚ) T o).submatrix id e).mulVecLin := by
      rw [Matrix.coe_mulVecLin, Matrix.mulVec_surjective_iff_isUnit,
        Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      exact hq
    exact h (incidence_connected o ((reindexed_incidence_surjective_iff T o e).mp hs))

section BinetCauchy

open Matrix Function Finset Equiv

variable {n E : Type*} [Fintype n] [DecidableEq n] [Fintype E]

private theorem det_mul_sum_injections (M : Matrix n E R) (N : Matrix E n R) :
    (M * N).det = ∑ f : n ↪ E, (M.submatrix id f).det * ∏ i, N (f i) i := by
  classical
  calc
    _ = ∑ p : n → E, ∑ σ : Perm n,
        (↑(↑(Perm.sign σ) : ℤ) : R) * ∏ i, M (σ i) (p i) * N (p i) i := by
      simp only [det_apply', mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
      rw [Finset.sum_comm]
    _ = ∑ p : n → E, (M.submatrix id p).det * ∏ i, N (p i) i := by
      apply sum_congr rfl
      intro p _
      simp only [det_apply', submatrix_apply, id_eq, prod_mul_distrib, sum_mul, mul_assoc]
    _ = _ := by
      trans ∑ p : n → E with Injective p, (M.submatrix id p).det * ∏ i, N (p i) i
      · refine (sum_subset (filter_subset _ _) fun p _ hp => ?_).symm
        have hp' : ¬Injective p := by simpa only [mem_filter_univ] using hp
        obtain ⟨i, j, he, hne⟩ : ∃ i j, p i = p j ∧ i ≠ j := by
          simpa [Injective, not_forall, and_comm] using hp'
        rw [det_zero_of_column_eq hne (fun k => congrArg (M k) he), zero_mul]
      · exact sum_bij (fun p hp => ⟨p, (mem_filter.mp hp).2⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => congrArg Function.Embedding.toFun h)
          (fun f _ => ⟨f, mem_filter.mpr ⟨mem_univ _, f.injective⟩, rfl⟩)
          (fun _ _ => rfl)

private abbrev SquareRows (n E : Type*) [Fintype n] :=
  {s : Finset E // s.card = Fintype.card n}

private def minorEnum (s : SquareRows n E) : n ≃ s.val :=
  Fintype.equivOfCardEq (s.property.symm.trans (Fintype.card_coe _).symm)

private def minorEmbedding (p : SquareRows n E × Perm n) : n ↪ E :=
  (p.2.trans (minorEnum p.1)).toEmbedding.trans (Embedding.subtype _)

private theorem minorEmbedding_range (p : SquareRows n E × Perm n) :
    univ.map (minorEmbedding p) = p.1.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact ((minorEnum p.1) (p.2 i)).property
  · intro hx
    obtain ⟨i, hi⟩ := (p.2.trans (minorEnum p.1)).surjective ⟨x, hx⟩
    exact mem_map.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩

private theorem minorEmbedding_bijective :
    Bijective (minorEmbedding : SquareRows n E × Perm n → n ↪ E) := by
  constructor
  · rintro ⟨s, σ⟩ ⟨t, τ⟩ h
    have hs : s = t := Subtype.ext <| by
      rw [← minorEmbedding_range (s, σ), ← minorEmbedding_range (t, τ), h]
    subst t
    congr 1
    ext i
    apply (minorEnum s).injective
    exact Subtype.ext (congrArg (fun f : n ↪ E => f i) h)
  · intro f
    let s : SquareRows n E := ⟨univ.map f, by simp⟩
    let g : n ≃ s.val := Equiv.ofBijective
      (fun i => ⟨f i, mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩)
      ⟨fun _ _ h => f.injective (congrArg Subtype.val h), by
        intro x
        obtain ⟨i, _, hi⟩ := mem_map.mp x.property
        exact ⟨i, Subtype.ext hi⟩⟩
    refine ⟨(s, g.trans (minorEnum s).symm), ?_⟩
    ext i
    change ((minorEnum s) ((minorEnum s).symm (g i))).val = f i
    rw [Equiv.apply_symm_apply]
    rfl

private theorem gram_det_sum [DecidableEq E] (B : Matrix E n R) :
    (B.transpose * B).det = ∑ s : SquareRows n E,
      (B.submatrix (fun i => (minorEnum s i).val) id).det ^ 2 := by
  classical
  rw [det_mul_sum_injections]
  rw [← (minorEmbedding_bijective (n := n) (E := E)).sum_comp]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  let A := B.submatrix (fun i => (minorEnum s i).val) id
  have h (σ : Perm n) :
      (B.transpose.submatrix id (minorEmbedding (s, σ))) =
        (A.submatrix σ id).transpose := rfl
  simp_rw [h, det_transpose]
  change (∑ σ : Perm n, (A.submatrix σ id).det * ∏ i, A (σ i) i) = A.det ^ 2
  calc
    _ = A.det * ∑ σ : Perm n, (↑(↑(Perm.sign σ) : ℤ) : R) * ∏ i, A (σ i) i := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro σ _
      rw [det_permute]
      ring
    _ = _ := by rw [← det_apply', pow_two]

end BinetCauchy

section SpanningTrees

variable {G : SimpleGraph V} {E : Type*} [Fintype E] [DecidableEq E]

private def edgeLabel (e : E ≃ G.edgeSet) : E ↪ Sym2 V :=
  e.toEmbedding.trans (Function.Embedding.subtype _)

private def remainingGraph (e : E ≃ G.edgeSet) (s : Finset E) : SimpleGraph V :=
  G.deleteEdges (s.map (edgeLabel e) : Set (Sym2 V))

private theorem remainingGraph_le (e : E ≃ G.edgeSet) (s : Finset E) :
    remainingGraph e s ≤ G :=
  G.deleteEdges_le _

private theorem mem_remainingGraph (e : E ≃ G.edgeSet) (s : Finset E) (x : E) :
    (e x).val ∈ (remainingGraph e s).edgeSet ↔ x ∉ s := by
  simp only [remainingGraph, edgeSet_deleteEdges, Set.mem_sdiff, (e x).property,
    Finset.mem_coe, true_and]
  change (edgeLabel e x ∉ s.map (edgeLabel e)) ↔ x ∉ s
  rw [Finset.mem_map']

private def remainingEdgeEquiv (e : E ≃ G.edgeSet) (s : Finset E) :
    {x : E // x ∉ s} ≃ (remainingGraph e s).edgeSet :=
  Equiv.ofBijective (fun x => ⟨(e x.val).val, (mem_remainingGraph e s x.val).mpr x.property⟩)
    ⟨fun _ _ h => Subtype.ext ((edgeLabel e).injective
      (congrArg (fun z : (remainingGraph e s).edgeSet => z.val) h)), by
      intro x
      let y : G.edgeSet := ⟨x.val, edgeSet_mono (remainingGraph_le e s) x.property⟩
      have hy : (e (e.symm y)).val ∈ (remainingGraph e s).edgeSet := by simpa [y] using x.property
      exact ⟨⟨e.symm y, (mem_remainingGraph e s _).mp hy⟩, Subtype.ext (by simp [y])⟩⟩

private def omittedEdges (e : E ≃ G.edgeSet) (T : SimpleGraph V) : Finset E := by
  classical
  exact Finset.univ.filter fun x => (e x).val ∉ T.edgeSet

private theorem mem_omittedEdges (e : E ≃ G.edgeSet) (T : SimpleGraph V) (x : E) :
    x ∈ omittedEdges e T ↔ (e x).val ∉ T.edgeSet := by
  classical
  simp [omittedEdges]

private theorem omittedEdges_remainingGraph (e : E ≃ G.edgeSet) (s : Finset E) :
    omittedEdges e (remainingGraph e s) = s := by
  classical
  ext x
  simp [mem_omittedEdges, mem_remainingGraph]

private theorem remainingGraph_omittedEdges (e : E ≃ G.edgeSet) {T : SimpleGraph V}
    (hle : T ≤ G) : remainingGraph e (omittedEdges e T) = T := by
  classical
  apply edgeSet_injective
  ext x
  by_cases hx : x ∈ G.edgeSet
  · obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
    have hv : (e y).val = x := congrArg Subtype.val hy
    rw [← hv, mem_remainingGraph, mem_omittedEdges, not_not]
  · exact iff_of_false
      (fun h => hx (edgeSet_mono (remainingGraph_le e _) h))
      (fun h => hx (edgeSet_mono hle h))

private theorem remaining_card (e : E ≃ G.edgeSet) (s : Finset E) :
    Nat.card (remainingGraph e s).edgeSet + s.card = Fintype.card E := by
  classical
  rw [← Nat.card_congr (remainingEdgeEquiv e s), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl]
  have hs := Finset.card_le_univ s
  rw [Fintype.card_coe]
  omega

private theorem tree_omitted_card (e : E ≃ G.edgeSet) (o : V)
    {T : SimpleGraph V} (hle : T ≤ G) (ht : T.IsTree) :
    (omittedEdges e T).card + Fintype.card {v : V // v ≠ o} = Fintype.card E := by
  have h := remaining_card e (omittedEdges e T)
  rw [remainingGraph_omittedEdges e hle] at h
  have hr := root_card o
  have ht' := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
  rw [Nat.card_eq_fintype_card (α := V)] at ht'
  omega

private def treeRowsEquiv {n : Type*} [Fintype n] (e : E ≃ G.edgeSet) (o : V)
    (hc : Fintype.card n + Fintype.card {v : V // v ≠ o} = Fintype.card E) :
    {s : SquareRows n E // (remainingGraph e s.val).IsTree} ≃
      {T : SimpleGraph V // T ≤ G ∧ T.IsTree} where
  toFun s := ⟨remainingGraph e s.val.val, remainingGraph_le e _, s.property⟩
  invFun T := ⟨⟨omittedEdges e T.val, by
    have h := tree_omitted_card e o T.property.1 T.property.2
    omega⟩, by simpa [remainingGraph_omittedEdges e T.property.1] using T.property.2⟩
  left_inv s := Subtype.ext (Subtype.ext (omittedEdges_remainingGraph e s.val.val))
  right_inv T := Subtype.ext (remainingGraph_omittedEdges e T.property.1)

end SpanningTrees

section RestrictCycles

variable {E W : Type*} [Fintype E] [DecidableEq E]

private def splice (s : Finset E) (u : s → ℤ) (v : {e : E // e ∉ s} → ℤ) : E → ℤ :=
  fun e => if h : e ∈ s then u ⟨e, h⟩ else v ⟨e, h⟩

private def leftColumns (D : Matrix W E ℤ) (s : Finset E) : Matrix W s ℤ :=
  D.submatrix id Subtype.val

private def rightColumns (D : Matrix W E ℤ) (s : Finset E) : Matrix W {e : E // e ∉ s} ℤ :=
  D.submatrix id Subtype.val

private theorem mulVec_splice (D : Matrix W E ℤ) (s : Finset E)
    (u : s → ℤ) (v : {e : E // e ∉ s} → ℤ) :
    D.mulVecLin (splice s u v) = (leftColumns D s).mulVecLin u +
      (rightColumns D s).mulVecLin v := by
  ext i
  change (∑ e, D i e * splice s u v e) =
    (∑ e : s, D i e.val * u e) + ∑ e : {e : E // e ∉ s}, D i e.val * v e
  rw [← Fintype.sum_subtype_add_sum_subtype (fun e => e ∈ s)
    (fun e => D i e * splice s u v e)]
  congr 1
  · refine Finset.sum_congr (Finset.ext fun x =>
      ⟨fun _ => @Finset.mem_univ _ (Finset.Subtype.fintype s) x,
        fun _ => @Finset.mem_univ _ (Subtype.fintype fun e => e ∈ s) x⟩) ?_
    intro e _
    simp [splice, e.property]
  · refine Finset.sum_congr (Finset.ext fun x =>
      ⟨fun _ => Finset.mem_univ x, fun _ => Finset.mem_univ x⟩) ?_
    intro e _
    simp [splice, e.property]

private def cycleRestriction (D : Matrix W E ℤ) (s : Finset E) :
    LinearMap.ker D.mulVecLin →ₗ[ℤ] (s → ℤ) :=
  (LinearMap.funLeft ℤ ℤ (Subtype.val : s → E)).comp (LinearMap.ker D.mulVecLin).subtype

private theorem cycleRestriction_bijective (D : Matrix W E ℤ) (s : Finset E)
    (hs : Function.Bijective (rightColumns D s).mulVecLin) :
    Function.Bijective (cycleRestriction D s) := by
  constructor
  · apply (injective_iff_map_eq_zero (cycleRestriction D s)).mpr
    intro x hx
    let v : {e : E // e ∉ s} → ℤ := fun e => x.val e.val
    have hsplice : x.val = splice s 0 v := by
      funext e
      by_cases he : e ∈ s
      · simpa [splice, he, cycleRestriction] using congrFun hx ⟨e, he⟩
      · simp [splice, he, v]
    have hv := LinearMap.mem_ker.mp x.property
    rw [hsplice, mulVec_splice, map_zero, zero_add] at hv
    rw [(injective_iff_map_eq_zero (rightColumns D s).mulVecLin).mp hs.1 v hv] at hsplice
    apply Subtype.ext
    rw [hsplice]
    funext e
    by_cases he : e ∈ s <;> simp [splice, he]
  · intro u
    obtain ⟨v, hv⟩ := hs.2 (-(leftColumns D s).mulVecLin u)
    refine ⟨⟨splice s u v, LinearMap.mem_ker.mpr ?_⟩, ?_⟩
    · rw [mulVec_splice, hv, add_neg_cancel]
    · funext e
      change splice s u v e.val = u e
      simp [splice, e.property]

private theorem cycleRestriction_not_injective (D : Matrix W E ℤ) (s : Finset E)
    (hs : ¬ Function.Injective (rightColumns D s).mulVecLin) :
    ¬ Function.Injective (cycleRestriction D s) := by
  intro hi
  apply hs
  apply (injective_iff_map_eq_zero (rightColumns D s).mulVecLin).mpr
  intro v hv
  let x : LinearMap.ker D.mulVecLin := ⟨splice s 0 v, LinearMap.mem_ker.mpr (by
    rw [mulVec_splice, hv, map_zero, add_zero])⟩
  have hx : cycleRestriction D s x = 0 := by
    funext e
    change splice s 0 v e.val = 0
    simp [splice, e.property]
  have hz := (injective_iff_map_eq_zero (cycleRestriction D s)).mp hi x hx
  funext e
  simpa [x, splice, e.property] using congrArg (fun c : LinearMap.ker D.mulVecLin =>
    c.val e.val) hz

end RestrictCycles

section LabeledIncidence

variable {G : SimpleGraph V} {E : Type*} [Fintype E] [DecidableEq E]

private def labeledIncidence (e : E ≃ G.edgeSet) (o : V) :
    Matrix {v : V // v ≠ o} E ℤ :=
  (incidence G o).submatrix id e

private theorem rightColumns_eq_incidence (e : E ≃ G.edgeSet) (o : V) (s : Finset E) :
    rightColumns (labeledIncidence e o) s =
      (incidence (remainingGraph e s) o).submatrix id (remainingEdgeEquiv e s) := rfl

private theorem rightColumns_bijective (e : E ≃ G.edgeSet) (o : V) (s : Finset E)
    (ht : (remainingGraph e s).IsTree) :
    Function.Bijective (rightColumns (labeledIncidence e o) s).mulVecLin := by
  classical
  let T := remainingGraph e s
  letI : Fintype T.edgeSet := Fintype.ofFinite _
  have hc : Nat.card T.edgeSet + 1 = Nat.card V :=
    (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
  rw [Nat.card_eq_fintype_card (α := V)] at hc
  have hcard : Fintype.card {v : V // v ≠ o} = Fintype.card T.edgeSet := by
    rw [← Nat.card_eq_fintype_card (α := T.edgeSet)]
    exact Nat.add_right_cancel ((root_card o).trans hc.symm)
  let q := Fintype.equivOfCardEq hcard
  have hdet := incidence_det T o q
  rw [if_pos ht, ← Int.isUnit_iff_natAbs_eq, ← Matrix.isUnit_iff_isUnit_det] at hdet
  have hb : Function.Bijective ((incidence (R := ℤ) T o).submatrix id q).mulVecLin :=
    ⟨Matrix.mulVec_injective_of_isUnit hdet, Matrix.mulVec_surjective_iff_isUnit.mpr hdet⟩
  rw [Matrix.mulVecLin_submatrix] at hb
  change Function.Bijective (fun x => (incidence (R := ℤ) T o).mulVecLin (x ∘ q.symm)) at hb
  let u := LinearEquiv.funCongrLeft ℤ ℤ q.symm
  have hT : Function.Bijective (incidence (R := ℤ) T o).mulVecLin := by
    refine ⟨?_, incidence_surjective o ht.connected⟩
    intro x y hxy
    have h := hb.1 (a₁ := u.symm x) (a₂ := u.symm y) (by
      change (incidence (R := ℤ) T o).mulVecLin (u (u.symm x)) =
        (incidence (R := ℤ) T o).mulVecLin (u (u.symm y))
      simpa only [LinearEquiv.apply_symm_apply] using hxy)
    exact u.symm.injective h
  rw [rightColumns_eq_incidence, Matrix.mulVecLin_submatrix]
  exact hT.comp (LinearEquiv.funCongrLeft ℤ ℤ (remainingEdgeEquiv e s).symm).bijective

private theorem rightColumns_not_injective (e : E ≃ G.edgeSet) (o : V) (s : Finset E)
    (hc : s.card + Fintype.card {v : V // v ≠ o} = Fintype.card E)
    (ht : ¬ (remainingGraph e s).IsTree) :
    ¬ Function.Injective (rightColumns (labeledIncidence e o) s).mulVecLin := by
  classical
  let T := remainingGraph e s
  letI : Fintype T.edgeSet := Fintype.ofFinite _
  have hcard : Fintype.card {v : V // v ≠ o} = Fintype.card T.edgeSet := by
    rw [← Nat.card_eq_fintype_card (α := T.edgeSet)]
    have h : Nat.card T.edgeSet + s.card = Fintype.card E := remaining_card e s
    omega
  let q := Fintype.equivOfCardEq hcard
  have hdet := incidence_det T o q
  rw [if_neg ht, Int.natAbs_eq_zero] at hdet
  obtain ⟨x, hx, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  intro hi
  apply hx
  let p := (remainingEdgeEquiv e s).trans q.symm
  have hsub : ((incidence (R := ℤ) T o).submatrix id q).mulVecLin =
      (rightColumns (labeledIncidence e o) s).mulVecLin.comp
        (LinearMap.funLeft ℤ ℤ p) := by
    have h : (incidence (R := ℤ) T o).submatrix id q =
        (rightColumns (labeledIncidence e o) s).submatrix id p.symm := by
      ext i j
      simp [rightColumns_eq_incidence, p, T]
    rw [h, Matrix.mulVecLin_submatrix]
    rfl
  have hi' : Function.Injective ((incidence (R := ℤ) T o).submatrix id q).mulVecLin := by
    rw [hsub]
    exact hi.comp (LinearEquiv.funCongrLeft ℤ ℤ p).injective
  exact (injective_iff_map_eq_zero _).mp hi' x hz

end LabeledIncidence

section CycleMinors

variable {E W n : Type*} [Fintype E] [DecidableEq E] [Fintype n] [DecidableEq n]

private def cycleBoundary (D : Matrix W E ℤ) (B : Matrix E n ℤ)
    (h : D.mulVecLin.comp B.mulVecLin = 0) :
    (n → ℤ) →ₗ[ℤ] LinearMap.ker D.mulVecLin :=
  B.mulVecLin.codRestrict _ fun x => LinearMap.mem_ker.mpr (DFunLike.congr_fun h x)

private theorem range_cycleBoundary (D : Matrix W E ℤ) (B : Matrix E n ℤ)
    (h : D.mulVecLin.comp B.mulVecLin = 0) :
    LinearMap.range (cycleBoundary D B h) =
      (LinearMap.range B.mulVecLin).comap (LinearMap.ker D.mulVecLin).subtype := by
  ext x
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, congrArg Subtype.val hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, Subtype.ext hv⟩

private theorem cycleBoundary_injective (D : Matrix W E ℤ) (B : Matrix E n ℤ)
    (h : D.mulVecLin.comp B.mulVecLin = 0) (hb : Function.Injective B.mulVecLin) :
    Function.Injective (cycleBoundary D B h) :=
  fun _ _ hx => hb (congrArg Subtype.val hx)

private def squareMinor (B : Matrix E n ℤ) (s : SquareRows n E) : Matrix n n ℤ :=
  B.submatrix (fun i => (minorEnum s i).val) id

private theorem squareMinor_det_of_bijective (D : Matrix W E ℤ) (B : Matrix E n ℤ)
    (h : D.mulVecLin.comp B.mulVecLin = 0) (hb : Function.Injective B.mulVecLin)
    (s : SquareRows n E) (hs : Function.Bijective (cycleRestriction D s.val)) :
    (squareMinor B s).det.natAbs =
      Nat.card ((LinearMap.ker D.mulVecLin) ⧸ LinearMap.range (cycleBoundary D B h)) := by
  classical
  let b := cycleBoundary D B h
  let e := (LinearEquiv.ofBijective (cycleRestriction D s.val) hs).trans
    (LinearEquiv.funCongrLeft ℤ ℤ (minorEnum s))
  let p := (Pi.basisFun ℤ n).map e.symm
  let q := (Pi.basisFun ℤ n).map (LinearEquiv.ofInjective b (cycleBoundary_injective D B h hb))
  have hm : p.toMatrix (Subtype.val ∘ q) = squareMinor B s := by
    ext i j
    simp only [p, q, Module.Basis.toMatrix_apply, Module.Basis.map_repr,
      LinearEquiv.symm_symm, Module.Basis.map_apply, Function.comp_apply,
      LinearEquiv.ofInjective_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change (B.mulVecLin (Pi.single j 1)) (minorEnum s i).val = B (minorEnum s i).val j
    simp [Matrix.mulVec_single_one]
  have hd := Submodule.natAbs_det_basis_change p (LinearMap.range b) q
  rw [Module.Basis.det_apply, hm] at hd
  exact hd

private theorem squareMinor_det_of_not_injective (D : Matrix W E ℤ) (B : Matrix E n ℤ)
    (h : D.mulVecLin.comp B.mulVecLin = 0) (s : SquareRows n E)
    (hs : ¬ Function.Injective (cycleRestriction D s.val))
    {m : ℕ} (hm : 0 < m)
    (hcard : Nat.card ((LinearMap.ker D.mulVecLin) ⧸ LinearMap.range (cycleBoundary D B h)) = m) :
    (squareMinor B s).det = 0 := by
  classical
  let b := cycleBoundary D B h
  let f := cycleRestriction D s.val
  change ¬ Function.Injective f at hs
  simp only [injective_iff_map_eq_zero f, not_forall] at hs
  obtain ⟨x, hx, hx0⟩ := hs
  have hmem : (m : ℤ) • x ∈ LinearMap.range b := by
    rw [natCast_zsmul, ← hcard]
    simpa using! AddSubgroup.nsmul_index_mem (LinearMap.range b).toAddSubgroup x
  obtain ⟨v, hv⟩ := hmem
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    rw [hv0, map_zero] at hv
    exact (smul_ne_zero (Int.natCast_ne_zero.mpr hm.ne') hx0) hv.symm
  · have hf : f (b v) = 0 := by rw [hv, map_smul, hx, smul_zero]
    funext i
    exact congrFun hf (minorEnum s i)

end CycleMinors

private theorem gram_spanningTrees {G : SimpleGraph V} {E n : Type*}
    [Fintype E] [DecidableEq E] [Fintype n] [DecidableEq n]
    (e : E ≃ G.edgeSet) (o : V) (hG : G.Connected) (B : Matrix E n ℤ)
    (h : (labeledIncidence e o).mulVecLin.comp B.mulVecLin = 0)
    (hb : Function.Injective B.mulVecLin)
    {m : ℕ} (hm : 0 < m)
    (hcard : Nat.card ((LinearMap.ker (labeledIncidence e o).mulVecLin) ⧸
      LinearMap.range (cycleBoundary (labeledIncidence e o) B h)) = m) :
    (B.transpose * B).det = (m : ℤ) ^ 2 * (spanningTreeCount G : ℤ) := by
  classical
  let D := labeledIncidence e o
  let b := cycleBoundary D B h
  have hfin : Finite ((LinearMap.ker D.mulVecLin) ⧸ LinearMap.range b) :=
    (Nat.card_ne_zero.mp (hcard.trans_ne hm.ne')).2
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  let t := omittedEdges e T
  have ht : (remainingGraph e t).IsTree := by simpa [t, remainingGraph_omittedEdges e hTG] using hT
  let p := LinearEquiv.ofBijective (cycleRestriction D t)
    (cycleRestriction_bijective D t (rightColumns_bijective e o t ht))
  have hsize : Fintype.card n = t.card := by
    have hr := (Submodule.finiteQuotient_iff (LinearMap.range b)).mp hfin
    rw [LinearMap.finrank_range_of_inj (cycleBoundary_injective D B h hb), p.finrank_eq,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hr
    exact hr
  have hc : Fintype.card n + Fintype.card {v : V // v ≠ o} = Fintype.card E := by
    rw [hsize]
    exact tree_omitted_card e o hTG hT
  rw [gram_det_sum]
  change (∑ s : SquareRows n E, (squareMinor B s).det ^ 2) = _
  have hs (s : SquareRows n E) : (squareMinor B s).det ^ 2 =
      if (remainingGraph e s.val).IsTree then (m : ℤ) ^ 2 else 0 := by
    by_cases hs : (remainingGraph e s.val).IsTree
    · rw [if_pos hs, ← Int.natAbs_eq_iff_sq_eq, Int.natAbs_natCast,
        squareMinor_det_of_bijective D B h hb s
          (cycleRestriction_bijective D s.val (rightColumns_bijective e o s.val hs))]
      exact hcard
    · rw [if_neg hs, squareMinor_det_of_not_injective D B h s
        (cycleRestriction_not_injective D s.val
          (rightColumns_not_injective e o s.val (by rw [s.property]; exact hc) hs))
        hm hcard, zero_pow (by decide)]
  simp_rw [hs]
  rw [← Finset.sum_filter, Finset.sum_const, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  rw [Nat.card_congr (treeRowsEquiv e o hc)]
  simp [spanningTreeCount, nsmul_eq_mul, mul_comm]

private def vertexSimplex (K : AbstractSimplicialComplex V) (v : V) : Simplex K 0 :=
  ⟨{v}, K.singleton_mem v, Finset.card_singleton _⟩

private def edgeSimplex (K : AbstractSimplicialComplex V) (e : (oneSkeleton K).edgeSet) :
    Simplex K 1 :=
  ⟨e.val.toFinset, by
    obtain ⟨s, hs⟩ := e
    induction s using Sym2.inductionOn with
    | _ a b =>
      have hab : (oneSkeleton K).Adj a b := hs
      rw [Sym2.toFinset_mk_eq]
      exact hab.2,
    Sym2.card_toFinset_of_not_isDiag _
      ((oneSkeleton K).not_isDiag_of_mem_edgeSet e.property)⟩

private def edgeSimplexEquiv (K : AbstractSimplicialComplex V) :
    (oneSkeleton K).edgeSet ≃ Simplex K 1 :=
  Equiv.ofBijective (edgeSimplex K) ⟨by
    intro e f h
    apply Subtype.ext
    apply Sym2.ext
    intro x
    have hv : e.val.toFinset = f.val.toFinset := congrArg Subtype.val h
    rw [← Sym2.mem_toFinset, hv, Sym2.mem_toFinset],
    by
      intro e
      obtain ⟨u, v, hne, he⟩ := Finset.card_eq_two.mp e.property.2
      let e' : (oneSkeleton K).edgeSet := ⟨s(u, v), ⟨hne, he ▸ e.property.1⟩⟩
      exact ⟨e', Subtype.ext (Sym2.toFinset_mk_eq.trans he.symm)⟩⟩

private theorem vertexSimplex_surjective (K : AbstractSimplicialComplex V) :
    Function.Surjective (vertexSimplex K) := by
  intro s
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp s.property.2
  exact ⟨v, Subtype.ext hv.symm⟩

private theorem boundary_zero_pair (K : AbstractSimplicialComplex V) (w : V)
    (s : Simplex K 1) {u v : V} (huv : u < v) (hs : s.val = {u, v}) :
    boundary K 0 (vertexSimplex K w) s =
      (if w = v then 1 else 0) - (if w = u then 1 else 0) := by
  simp only [boundary, vertexSimplex, hs]
  rw [Finset.sum_insert (by simpa using huv.ne)]
  have heu : ({u, v} : Finset V).erase u = {v} :=
    Finset.erase_insert (by simpa using huv.ne)
  have hev : ({u, v} : Finset V).erase v = {u} := by
    rw [Finset.pair_comm]
    exact Finset.erase_insert (by simpa using huv.ne')
  simp [heu, hev, Finset.filter_insert, Finset.filter_singleton, huv,
    not_lt_of_ge huv.le, eq_comm (a := w)]
  split <;> split <;> simp

private theorem boundary_zero_edge (K : AbstractSimplicialComplex V) (w : V)
    (e : (oneSkeleton K).edgeSet) :
    boundary K 0 (vertexSimplex K w) (edgeSimplex K e) =
      (if w = high e.val then 1 else 0) - (if w = low e.val then 1 else 0) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : u ≠ v := (show (oneSkeleton K).Adj u v from he).1
    simp only [high_mk, low_mk]
    rcases huv.lt_or_gt with h | h
    · simpa only [max_eq_right h.le, min_eq_left h.le] using
        boundary_zero_pair K w (edgeSimplex K ⟨s(u, v), he⟩) h Sym2.toFinset_mk_eq
    · simpa only [max_eq_left h.le, min_eq_right h.le] using
        boundary_zero_pair K w (edgeSimplex K ⟨s(u, v), he⟩) h
          (Sym2.toFinset_mk_eq.trans (Finset.pair_comm _ _))

private def simplexIncidence (K : AbstractSimplicialComplex V) (o : V) :
    Matrix {v : V // v ≠ o} (Simplex K 1) ℤ :=
  labeledIncidence (edgeSimplexEquiv K).symm o

private theorem simplexIncidence_eq (K : AbstractSimplicialComplex V) (o : V)
    (v : {v : V // v ≠ o}) (e : Simplex K 1) :
    simplexIncidence K o v e = boundary K 0 (vertexSimplex K v.val) e := by
  obtain ⟨e, rfl⟩ := (edgeSimplexEquiv K).surjective e
  change incidence _ o v ((edgeSimplexEquiv K).symm ((edgeSimplexEquiv K) e)) = _
  rw [Equiv.symm_apply_apply]
  exact (boundary_zero_edge K v.val e).symm

private theorem boundary_zero_sum (K : AbstractSimplicialComplex V) (e : Simplex K 1) :
    ∑ v : V, boundary K 0 (vertexSimplex K v) e = 0 := by
  classical
  obtain ⟨e, rfl⟩ := (edgeSimplexEquiv K).surjective e
  change (∑ v : V, boundary K 0 (vertexSimplex K v) (edgeSimplex K e)) = 0
  simp_rw [boundary_zero_edge, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, sub_self]

private theorem cycles_eq_reduced_ker (K : AbstractSimplicialComplex V) (o : V) :
    oneCycles K = LinearMap.ker (simplexIncidence K o).mulVecLin := by
  classical
  ext x
  simp only [oneCycles, LinearMap.mem_ker]
  have h (v : {v : V // v ≠ o}) :
      (simplexIncidence K o).mulVecLin x v = (boundary K 0).mulVecLin x
        (vertexSimplex K v.val) := by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, simplexIncidence_eq]
  constructor
  · intro hx
    ext v
    simp [h, hx]
  · intro hx
    have hvanish (v : V) (hv : v ≠ o) :
        (boundary K 0).mulVecLin x (vertexSimplex K v) = 0 := by
      rw [← h ⟨v, hv⟩, hx]
      rfl
    have hz : ∑ v : V, (boundary K 0).mulVecLin x (vertexSimplex K v) = 0 := by
      change (∑ v : V, ∑ e, boundary K 0 (vertexSimplex K v) e * x e) = 0
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, boundary_zero_sum, zero_mul]
      simp
    have ho : (boundary K 0).mulVecLin x (vertexSimplex K o) = 0 := by
      rw [← hz, ← Finset.add_sum_erase _ _ (Finset.mem_univ o)]
      rw [Finset.sum_eq_zero (fun v hv => hvanish v (Finset.ne_of_mem_erase hv)), add_zero]
    ext v
    obtain ⟨w, rfl⟩ := vertexSimplex_surjective K v
    by_cases hw : w = o
    · simpa [hw] using ho
    · exact hvanish w hw

private theorem ordered_triangle (t : Finset V) (ht : t.card = 3) :
    ∃ a b c : V, a < b ∧ b < c ∧ t = {a, b, c} := by
  let e := t.orderIsoOfFin ht
  refine ⟨(e 0).val, (e 1).val, (e 2).val, e.strictMono (by decide),
    e.strictMono (by decide), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    have hv : (e i).val = x := congrArg Subtype.val hi
    fin_cases i <;> simp_all
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl) <;> exact Subtype.property _

private def pairSimplex (K : AbstractSimplicialComplex V) (t : Simplex K 2)
    {a b : V} (hab : a < b) (h : ({a, b} : Finset V) ⊆ t.val) : Simplex K 1 :=
  ⟨{a, b}, K.isRelLowerSet_faces.mem_of_le t.property.1 h (by simp),
    Finset.card_pair hab.ne⟩

private theorem simplexIncidence_pair (K : AbstractSimplicialComplex V) (o : V)
    (s : Simplex K 1) {a b : V} (hab : a < b) (hs : s.val = {a, b}) :
    (simplexIncidence K o).mulVecLin (Pi.single s 1) = delta o b - delta o a := by
  ext v
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Pi.sub_apply, delta, simplexIncidence_eq]
  exact boundary_zero_pair K v.val s hab hs

private theorem boundary_one_triangle (K : AbstractSimplicialComplex V) (t : Simplex K 2)
    {a b c : V} (hab : a < b) (hbc : b < c) (ht : t.val = {a, b, c})
    (p q r : Simplex K 1) (hp : p.val = {a, b}) (hq : q.val = {a, c})
    (hr : r.val = {b, c}) :
    (boundary K 1).mulVecLin (Pi.single t 1) =
      Pi.single r 1 - Pi.single q 1 + Pi.single p 1 := by
  have hac := hab.trans hbc
  have ha : a ∉ ({b, c} : Finset V) := by simp [hab.ne, hac.ne]
  have hb : b ∉ ({c} : Finset V) := by simp [hbc.ne]
  have hea : ({a, b, c} : Finset V).erase a = {b, c} := Finset.erase_insert ha
  have heb : ({a, b, c} : Finset V).erase b = {a, c} := by
    rw [Finset.erase_insert_of_ne hab.ne, Finset.erase_insert hb]
  have hec : ({a, b, c} : Finset V).erase c = {a, b} := by
    simp [Finset.erase_insert_of_ne hac.ne, Finset.erase_insert_of_ne hbc.ne]
  ext e
  have hp' : ({a, b} : Finset V) = e.val ↔ p = e := by
    rw [← hp, Subtype.ext_iff]
  have hq' : ({a, c} : Finset V) = e.val ↔ q = e := by
    rw [← hq, Subtype.ext_iff]
  have hr' : ({b, c} : Finset V) = e.val ↔ r = e := by
    rw [← hr, Subtype.ext_iff]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Pi.add_apply, Pi.sub_apply, Pi.single_apply, boundary, ht]
  rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
  simp only [hea, heb, hec, hp', hq', hr', Finset.filter_insert, Finset.filter_singleton,
    lt_irrefl, hab, hbc, hac, not_lt_of_ge hab.le, not_lt_of_ge hac.le, not_lt_of_ge hbc.le,
    if_true, if_false, Finset.card_empty, insert_empty_eq, Finset.card_singleton,
    Finset.card_pair hab.ne, eq_comm (a := e) (b := r), eq_comm (a := e) (b := q),
    eq_comm (a := e) (b := p)]
  split_ifs <;> norm_num

private theorem simplexIncidence_boundary (K : AbstractSimplicialComplex V) (o : V) :
    (simplexIncidence K o).mulVecLin.comp (boundary K 1).mulVecLin = 0 := by
  classical
  apply (Pi.basisFun ℤ (Simplex K 2)).ext
  intro t
  obtain ⟨a, b, c, hab, hbc, ht⟩ := ordered_triangle t.val t.property.2
  let p := pairSimplex K t hab (by rw [ht]; simp [Finset.insert_subset_iff])
  let q := pairSimplex K t (hab.trans hbc) (by rw [ht]; simp [Finset.insert_subset_iff])
  let r := pairSimplex K t hbc (by rw [ht]; simp [Finset.insert_subset_iff])
  simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.zero_apply]
  rw [boundary_one_triangle K t hab hbc ht p q r rfl rfl rfl]
  simp only [map_add, map_sub]
  rw [simplexIncidence_pair K o r hbc rfl, simplexIncidence_pair K o q (hab.trans hbc) rfl,
    simplexIncidence_pair K o p hab rfl]
  abel

private theorem solution_aux (K : AbstractSimplicialComplex V)
    (hG : (oneSkeleton K).Connected) {m : ℕ} (hm : 0 < m)
    (hb : LinearMap.ker (boundary K 1).mulVecLin = ⊥)
    (hH : Nonempty (reducedHomologyOne K ≃+ ZMod m)) :
    ((boundary K 1).transpose * boundary K 1).det =
      (m : ℤ) ^ 2 * (spanningTreeCount (oneSkeleton K) : ℤ) := by
  classical
  let o := Classical.choice hG.nonempty
  let e := (edgeSimplexEquiv K).symm
  have h : (labeledIncidence e o).mulVecLin.comp (boundary K 1).mulVecLin = 0 :=
    simplexIncidence_boundary K o
  refine gram_spanningTrees e o hG (boundary K 1) h (LinearMap.ker_eq_bot.mp hb) hm ?_
  rw [range_cycleBoundary]
  change Nat.card ((LinearMap.ker (simplexIncidence K o).mulVecLin) ⧸
    (LinearMap.range (boundary K 1).mulVecLin).comap
      (LinearMap.ker (simplexIncidence K o).mulVecLin).subtype) = m
  rw [← cycles_eq_reduced_ker]
  obtain ⟨f⟩ := hH
  exact (Nat.card_congr f.toEquiv).trans (Nat.card_zmod m)

end
end OMA.Mo301361

theorem OMA.solution : type_of% @OMA.S_mo_301361.main := by
  intro V _ _ G K m hm hG he _ _ hb hH
  subst G
  exact OMA.Mo301361.solution_aux K hG hm hb hH
