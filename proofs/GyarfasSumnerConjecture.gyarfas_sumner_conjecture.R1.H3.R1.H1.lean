import OMAReductions.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1

/-!
# Proof of `GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H3.R1.H1`

Proves the sharp 7-vertex lower bound for every finite connected graph (in particular every tree)
of radius `≥ 3` having a vertex `v₀` of degree `≥ 3`:
1. Take a shortest walk `v₀ — x₁ — x₂ — x₃ — … — u` of length `≥ 3` from `v₀` (distances from
   `v₀` are `0, 1, 2, 3`), together with two additional neighbors `y₁, y₂` of `v₀` distinct from
   `x₁` (giving `6` pairwise distinct vertices).
2. By radius `≥ 3`, some vertex `z` lies at distance `≥ 3` from `x₁`; all `6` previous vertices
   lie at distance `≤ 2` from `x₁`, yielding `7` distinct vertices.
3. Transport `T` along `(Fintype.equivFin W).symm` via `SimpleGraph.Iso.comap`, preserving
   `IsTree`, distances, degrees, and `IsChiBoundedBy`.
-/

open GyarfasSumnerConjecture

private lemma walk_ge_three {W : Type} {T : SimpleGraph W} {u v : W}
    (p : T.Walk u v) (hp : 3 ≤ p.length) :
    ∃ (x₁ x₂ x₃ : W) (q : T.Walk x₃ v),
      T.Adj u x₁ ∧ T.Adj x₁ x₂ ∧ T.Adj x₂ x₃ ∧ p.length = q.length + 3 := by
  cases p with
  | nil =>
    simp only [SimpleGraph.Walk.length_nil] at hp
    omega
  | cons h01 p1 =>
    cases p1 with
    | nil =>
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hp
      omega
    | cons h12 p2 =>
      cases p2 with
      | nil =>
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hp
        omega
      | cons h23 q =>
        exact ⟨_, _, _, q, h01, h12, h23, by simp only [SimpleGraph.Walk.length_cons]⟩

theorem OMA.solution :
    OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1.H1 := by
  intro W _ _ T _ hT hrad hdeg
  obtain ⟨v₀, hv₀⟩ := hdeg
  have hex_u : ∃ u : W, 3 ≤ T.dist v₀ u := by
    by_contra hno
    exact hrad ⟨v₀, fun w => by by_contra hgt; exact hno ⟨w, by omega⟩⟩
  obtain ⟨u, hu⟩ := hex_u
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist v₀ u
  obtain ⟨x₁, x₂, x₃, q, h01, h12, h23, hlen⟩ := walk_ge_three p (by omega)
  have hd0 : T.dist v₀ v₀ = 0 := T.dist_self
  have hd1 : T.dist v₀ x₁ = 1 := T.dist_eq_one_iff_adj.mpr h01
  have hd2 : T.dist v₀ x₂ = 2 := by
    have hle : T.dist v₀ x₂ ≤ 2 :=
      T.dist_le (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 .nil))
    have htri := hT.connected.dist_triangle (u := v₀) (v := x₂) (w := u)
    have hq1 : T.dist x₂ u ≤ q.length + 1 := T.dist_le (SimpleGraph.Walk.cons h23 q)
    omega
  have hd3 : T.dist v₀ x₃ = 3 := by
    have hle : T.dist v₀ x₃ ≤ 3 :=
      T.dist_le (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h23 .nil)))
    have htri := hT.connected.dist_triangle (u := v₀) (v := x₃) (w := u)
    have hq0 : T.dist x₃ u ≤ q.length := T.dist_le q
    omega
  have hx1_mem : x₁ ∈ T.neighborFinset v₀ := (T.mem_neighborFinset v₀ x₁).mpr h01
  have herase_card : 1 < ((T.neighborFinset v₀).erase x₁).card := by
    rw [Finset.card_erase_of_mem hx1_mem, T.card_neighborFinset_eq_degree]
    omega
  obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp herase_card
  have hy1_ne : y₁ ≠ x₁ := (Finset.mem_erase.mp hy₁).1
  have hy2_ne : y₂ ≠ x₁ := (Finset.mem_erase.mp hy₂).1
  have hvy1 : T.Adj v₀ y₁ := (T.mem_neighborFinset v₀ y₁).mp (Finset.mem_erase.mp hy₁).2
  have hvy2 : T.Adj v₀ y₂ := (T.mem_neighborFinset v₀ y₂).mp (Finset.mem_erase.mp hy₂).2
  have hdy1 : T.dist v₀ y₁ = 1 := T.dist_eq_one_iff_adj.mpr hvy1
  have hdy2 : T.dist v₀ y₂ = 1 := T.dist_eq_one_iff_adj.mpr hvy2
  have hex_z : ∃ z : W, 3 ≤ T.dist x₁ z := by
    by_contra hno
    exact hrad ⟨x₁, fun w => by by_contra hgt; exact hno ⟨w, by omega⟩⟩
  obtain ⟨z, hz⟩ := hex_z
  have hzx1 : T.dist x₁ x₁ = 0 := T.dist_self
  have hzv0 : T.dist x₁ v₀ = 1 := T.dist_eq_one_iff_adj.mpr h01.symm
  have hzx2 : T.dist x₁ x₂ = 1 := T.dist_eq_one_iff_adj.mpr h12
  have hzx3 : T.dist x₁ x₃ ≤ 2 :=
    T.dist_le (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h23 .nil))
  have hzy1 : T.dist x₁ y₁ ≤ 2 :=
    T.dist_le (SimpleGraph.Walk.cons h01.symm (SimpleGraph.Walk.cons hvy1 .nil))
  have hzy2 : T.dist x₁ y₂ ≤ 2 :=
    T.dist_le (SimpleGraph.Walk.cons h01.symm (SimpleGraph.Walk.cons hvy2 .nil))
  have hny1 : y₁ ∉ ({y₂} : Finset W) := by
    simp only [Finset.mem_singleton]
    exact hy12
  have hnx3 : x₃ ∉ ({y₁, y₂} : Finset W) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl) <;> omega
  have hnx2 : x₂ ∉ ({x₃, y₁, y₂} : Finset W) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl) <;> omega
  have hnx1 : x₁ ∉ ({x₂, x₃, y₁, y₂} : Finset W) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · omega
    · omega
    · exact hy1_ne rfl
    · exact hy2_ne rfl
  have hnv0 : v₀ ∉ ({x₁, x₂, x₃, y₁, y₂} : Finset W) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl) <;> omega
  have hnz : z ∉ ({v₀, x₁, x₂, x₃, y₁, y₂} : Finset W) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
  let S : Finset W := {z, v₀, x₁, x₂, x₃, y₁, y₂}
  have hScard : S.card = 7 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem hnz, Finset.card_insert_of_notMem hnv0,
      Finset.card_insert_of_notMem hnx1, Finset.card_insert_of_notMem hnx2,
      Finset.card_insert_of_notMem hnx3, Finset.card_insert_of_notMem hny1,
      Finset.card_singleton]
  have h7 : 7 ≤ Fintype.card W := by
    calc
      7 = S.card := hScard.symm
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ S)
      _ = Fintype.card W := Finset.card_univ
  let f : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  let T' : SimpleGraph (Fin (Fintype.card W)) := T.comap f
  let e : T' ≃g T := SimpleGraph.Iso.comap f T
  have hT' : T'.IsTree := e.isTree_iff.mpr hT
  have hdist_eq : ∀ a b : Fin (Fintype.card W), T'.dist a b = T.dist (e a) (e b) := by
    intro a b
    apply le_antisymm
    · obtain ⟨pw, hpw⟩ := hT.connected.exists_walk_length_eq_dist (e a) (e b)
      let q' : T'.Walk a b :=
        (pw.map e.symm.toRelEmbedding.toRelHom).copy (e.symm_apply_apply a) (e.symm_apply_apply b)
      have hle : T'.dist a b ≤ q'.length := T'.dist_le q'
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map, hpw] at hle
      exact hle
    · obtain ⟨pw, hpw⟩ := hT'.connected.exists_walk_length_eq_dist a b
      have hle : T.dist (e a) (e b) ≤ (pw.map e.toRelEmbedding.toRelHom).length := T.dist_le _
      rw [SimpleGraph.Walk.length_map, hpw] at hle
      exact hle
  have hrad' : ¬ ∃ c : Fin (Fintype.card W), ∀ w : Fin (Fintype.card W), T'.dist c w ≤ 2 := by
    rintro ⟨c, hc⟩
    refine hrad ⟨e c, fun x => ?_⟩
    have hcx := hc (e.symm x)
    rw [hdist_eq, e.apply_symm_apply] at hcx
    exact hcx
  have hdeg' : ∀ [DecidableRel T'.Adj], ∃ w : Fin (Fintype.card W), 3 ≤ T'.degree w := by
    intro _
    refine ⟨e.symm v₀, ?_⟩
    have hcard : (T'.neighborFinset (e.symm v₀)).card = (T.neighborFinset v₀).card := by
      refine Finset.card_bij (fun i _ => e i) (fun i hi => ?_)
        (fun i _ j _ hij => e.injective hij) (fun x hx => ?_)
      · refine (T.mem_neighborFinset v₀ (e i)).mpr ?_
        have hadj : T'.Adj (e.symm v₀) i := (T'.mem_neighborFinset (e.symm v₀) i).mp hi
        have hmap := e.map_rel_iff.mpr hadj
        rwa [e.apply_symm_apply] at hmap
      · refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
        refine (T'.mem_neighborFinset (e.symm v₀) (e.symm x)).mpr ?_
        exact e.symm.map_rel_iff.mpr ((T.mem_neighborFinset v₀ x).mp hx)
    rw [← T'.card_neighborFinset_eq_degree, hcard, T.card_neighborFinset_eq_degree]
    exact hv₀
  have htrans : ∀ g : ℕ → ℕ, IsChiBoundedBy T' g → IsChiBoundedBy T g := by
    intro g hg V _ _ G _ hnot
    refine hg G (fun hcont => hnot ?_)
    obtain ⟨φ⟩ := hcont
    exact ⟨e.symm.toRelEmbedding.trans φ⟩
  exact ⟨h7, T', hT', hrad', hdeg', htrans⟩
