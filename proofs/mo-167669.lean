import OMAStatements.S_mo_167669
import Mathlib

open OMA.S_mo_167669

private def c4Adj (a b : Fin 4) : Prop :=
  a - b = 1 ∨ b - a = 1

private instance : DecidableRel c4Adj := fun a b =>
  inferInstanceAs (Decidable (a - b = 1 ∨ b - a = 1))

private def c4Dist (a b : Fin 4) : ℕ :=
  if a = b then 0 else if c4Adj a b then 1 else 2

private def KnC4 (n : ℕ) : SimpleGraph (Fin n × Fin 4) where
  Adj u v := (u.1 ≠ v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ c4Adj u.2 v.2)
  symm := ⟨by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, j⟩ (⟨h, _⟩ | ⟨_, h⟩)
    · exact h rfl
    · have hno : ∀ a : Fin 4, ¬ c4Adj a a := by decide
      exact absurd h (hno j)⟩

private instance (n : ℕ) : DecidableRel (KnC4 n).Adj := fun u v =>
  inferInstanceAs (Decidable ((u.1 ≠ v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ c4Adj u.2 v.2)))

private def exactDist {n : ℕ} (u v : Fin n × Fin 4) : ℕ :=
  (if u.1 = v.1 then 0 else 1) + c4Dist u.2 v.2

private lemma c4Dist_triangle_adj {a x b : Fin 4} (h : c4Adj a x) :
    c4Dist a b ≤ 1 + c4Dist x b := by
  revert a x b h
  decide

private lemma exactDist_le_walk_length {n : ℕ} :
    ∀ {u v : Fin n × Fin 4} (w : (KnC4 n).Walk u v), exactDist u v ≤ w.length
  | _, _, .nil => by
    simp [exactDist, c4Dist]
  | u, v, .cons hadj w => by
    have ih := exactDist_le_walk_length w
    simp only [SimpleGraph.Walk.length_cons]
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [exactDist] at ih ⊢
      rw [h2]
      split_ifs <;> omega
    · simp only [exactDist] at ih ⊢
      have htri := c4Dist_triangle_adj (b := v.2) h2
      rw [h1]
      omega

private lemma c4Adj_step {a b : Fin 4} (h0 : a ≠ b) (h1 : ¬ c4Adj a b) :
    c4Adj (a + 1) b := by
  revert a b h0 h1; decide

private def c4Walk {n : ℕ} (i : Fin n) (a b : Fin 4) :
    (KnC4 n).Walk (i, a) (i, b) :=
  if h0 : a = b then
    SimpleGraph.Walk.nil.copy rfl (Prod.ext rfl h0)
  else if h1 : c4Adj a b then
    SimpleGraph.Walk.cons (v := (i, b)) (Or.inr ⟨rfl, h1⟩) SimpleGraph.Walk.nil
  else
    SimpleGraph.Walk.cons (v := (i, a + 1)) (Or.inr ⟨rfl, Or.inr (by simp)⟩)
      (SimpleGraph.Walk.cons (v := (i, b)) (Or.inr ⟨rfl, c4Adj_step h0 h1⟩) SimpleGraph.Walk.nil)

private lemma c4Walk_length {n : ℕ} (i : Fin n) (a b : Fin 4) :
    (c4Walk (n := n) i a b).length = c4Dist a b := by
  dsimp only [c4Walk, c4Dist]
  split_ifs with h0 h1
  · rw [SimpleGraph.Walk.length_copy]; rfl
  · rfl
  · rfl

private def exactWalk {n : ℕ} (u v : Fin n × Fin 4) :
    (KnC4 n).Walk u v :=
  if h1 : u.1 = v.1 then
    (c4Walk v.1 u.2 v.2).copy (Prod.ext h1.symm rfl) (Prod.eta v)
  else
    SimpleGraph.Walk.cons
      (v := (v.1, u.2)) (Or.inl ⟨h1, rfl⟩)
      ((c4Walk v.1 u.2 v.2).copy rfl (Prod.eta v))

private lemma exactWalk_length {n : ℕ} (u v : Fin n × Fin 4) :
    (exactWalk u v).length = exactDist u v := by
  dsimp only [exactWalk, exactDist]
  split_ifs with h1
  · rw [SimpleGraph.Walk.length_copy, c4Walk_length]; simp
  · change ((c4Walk v.1 u.2 v.2).copy rfl (Prod.eta v)).length + 1 = 1 + c4Dist u.2 v.2
    rw [SimpleGraph.Walk.length_copy, c4Walk_length]; ring

private lemma knC4_reachable {n : ℕ} (u v : Fin n × Fin 4) :
    (KnC4 n).Reachable u v :=
  ⟨exactWalk u v⟩

private lemma knC4_dist_eq {n : ℕ} (u v : Fin n × Fin 4) :
    (KnC4 n).dist u v = exactDist u v := by
  apply le_antisymm
  · rw [← exactWalk_length u v]
    exact SimpleGraph.dist_le (exactWalk u v)
  · rw [SimpleGraph.dist_eq_sInf]
    apply le_csInf
    · exact ⟨(exactWalk u v).length, ⟨exactWalk u v, rfl⟩⟩
    · rintro d ⟨w, rfl⟩
      exact exactDist_le_walk_length w

private lemma knC4_connected {n : ℕ} (hn : 3 ≤ n) :
    (KnC4 n).Connected := by
  letI : Nonempty (Fin n × Fin 4) := ⟨(⟨0, by omega⟩, 0)⟩
  exact ⟨fun u v => knC4_reachable u v⟩

private lemma c4Dist_le_two (a b : Fin 4) : c4Dist a b ≤ 2 := by
  revert a b; decide

private lemma knC4_diam_eq {n : ℕ} (hn : 3 ≤ n) :
    (KnC4 n).diam = 3 := by
  have hconn := knC4_connected hn
  letI : Nonempty (Fin n × Fin 4) := hconn.nonempty
  have he : (KnC4 n).ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  apply le_antisymm
  · rw [SimpleGraph.diam_def]
    have hsup : ⨆ p : (Fin n × Fin 4) × (Fin n × Fin 4), (KnC4 n).edist p.1 p.2 ≤ (3 : ℕ) := by
      apply iSup_le
      rintro ⟨u, v⟩
      have hle : (KnC4 n).dist u v ≤ 3 := by
        rw [knC4_dist_eq]
        unfold exactDist
        have := c4Dist_le_two u.2 v.2
        split_ifs <;> omega
      have hed : (KnC4 n).edist u v ≤ ((exactWalk u v).length : ℕ∞) :=
        SimpleGraph.edist_le (exactWalk u v)
      have hlen : (exactWalk u v).length ≤ 3 := by
        rw [exactWalk_length, ← knC4_dist_eq]
        exact hle
      exact hed.trans (Nat.cast_le.mpr hlen)
    exact ENat.toNat_le_of_le_natCast hsup
  · have h3 : (KnC4 n).dist (⟨0, by omega⟩, 0) (⟨1, by omega⟩, 2) = 3 := by
      rw [knC4_dist_eq]
      simp [exactDist, c4Dist, c4Adj]
      decide
    rw [← h3]
    exact SimpleGraph.dist_le_diam he

private lemma subdegree_knC4_eq {n : ℕ} (α : Fin n × Fin 4) (d : ℕ) :
    subdegree (KnC4 n) α d =
      (Finset.univ.filter (fun j : Fin 4 => c4Dist α.2 j = d)).card +
        (n - 1) * (Finset.univ.filter (fun j : Fin 4 => 1 + c4Dist α.2 j = d)).card := by
  unfold subdegree
  have hcongr : {v : Fin n × Fin 4 // (KnC4 n).dist α v = d} ≃
      {v : Fin n × Fin 4 // exactDist α v = d} :=
    Equiv.subtypeEquivRight (fun v => by rw [knC4_dist_eq])
  rw [Nat.card_congr hcongr, Nat.card_eq_fintype_card]
  have hpart : Fintype.card {v : Fin n × Fin 4 // exactDist α v = d} =
      ∑ i : Fin n, (Finset.univ.filter (fun j : Fin 4 =>
        (if α.1 = i then 0 else 1) + c4Dist α.2 j = d)).card := by
    simp_rw [← Fintype.card_subtype]
    rw [← Fintype.card_sigma]
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨⟨i, j⟩, hij⟩ => ⟨i, ⟨j, by simpa [exactDist] using hij⟩⟩
        invFun := fun ⟨i, ⟨j, hij⟩⟩ => ⟨(i, j), by simpa [exactDist] using hij⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [hpart, ← Finset.add_sum_erase _ _ (Finset.mem_univ α.1)]
  simp only [↓reduceIte, zero_add]
  congr 1
  have hconst : ∀ i ∈ Finset.univ.erase α.1,
      (Finset.univ.filter (fun j : Fin 4 =>
        (if α.1 = i then 0 else 1) + c4Dist α.2 j = d)).card =
      (Finset.univ.filter (fun j : Fin 4 => 1 + c4Dist α.2 j = d)).card := by
    intro i hi
    have hne : α.1 ≠ i := (Finset.mem_erase.mp hi).1.symm
    simp [hne]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ α.1), Finset.card_fin, smul_eq_mul]

private lemma c4_count_0 (a : Fin 4) :
    (Finset.univ.filter (fun j : Fin 4 => c4Dist a j = 0)).card = 1 := by
  revert a; decide

private lemma c4_count_1 (a : Fin 4) :
    (Finset.univ.filter (fun j : Fin 4 => c4Dist a j = 1)).card = 2 := by
  revert a; decide

private lemma c4_count_2 (a : Fin 4) :
    (Finset.univ.filter (fun j : Fin 4 => c4Dist a j = 2)).card = 1 := by
  revert a; decide

private lemma c4_count_3 (a : Fin 4) :
    (Finset.univ.filter (fun j : Fin 4 => c4Dist a j = 3)).card = 0 := by
  revert a; decide

private lemma c4_one_count_0 (a : Fin 4) :
    (Finset.univ.filter (fun j : Fin 4 => 1 + c4Dist a j = 0)).card = 0 := by
  revert a; decide

private lemma c4_one_count_1 (a : Fin 4) :
    (Finset.univ.filter (fun j : Fin 4 => 1 + c4Dist a j = 1)).card = 1 := by
  revert a; decide

private lemma c4_one_count_2 (a : Fin 4) :
    (Finset.univ.filter (fun j : Fin 4 => 1 + c4Dist a j = 2)).card = 2 := by
  revert a; decide

private lemma c4_one_count_3 (a : Fin 4) :
    (Finset.univ.filter (fun j : Fin 4 => 1 + c4Dist a j = 3)).card = 1 := by
  revert a; decide

private lemma knC4_regular {n : ℕ} (hn : 3 ≤ n) :
    (KnC4 n).IsRegularOfDegree (n + 1) := by
  intro u
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : subdegree (KnC4 n) u 1 = n + 1 := by
    rw [subdegree_knC4_eq, c4_count_1, c4_one_count_1]
    omega
  rw [← hsub]
  unfold subdegree
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset, SimpleGraph.dist_eq_one_iff_adj]

private lemma knC4_unimodal {n : ℕ} (hn : 3 ≤ n) :
    HasUnimodalSubdegrees (KnC4 n) := by
  intro α
  rw [knC4_diam_eq hn]
  refine ⟨2, by omega, ?_, ?_⟩
  · intro i j hij hjm
    have h0 : subdegree (KnC4 n) α 0 = 1 := by
      rw [subdegree_knC4_eq, c4_count_0, c4_one_count_0]; omega
    have h1 : subdegree (KnC4 n) α 1 = n + 1 := by
      rw [subdegree_knC4_eq, c4_count_1, c4_one_count_1]; omega
    have h2 : subdegree (KnC4 n) α 2 = 2 * n - 1 := by
      rw [subdegree_knC4_eq, c4_count_2, c4_one_count_2]; omega
    have hj : j ≤ 2 := hjm
    have hi : i ≤ 2 := hij.trans hj
    interval_cases i <;> interval_cases j <;> simp_all <;> omega
  · intro i j hmi hij hjd
    have h2 : subdegree (KnC4 n) α 2 = 2 * n - 1 := by
      rw [subdegree_knC4_eq, c4_count_2, c4_one_count_2]; omega
    have h3 : subdegree (KnC4 n) α 3 = n - 1 := by
      rw [subdegree_knC4_eq, c4_count_3, c4_one_count_3]; omega
    have hi : 2 ≤ i := hmi
    have hj : j ≤ 3 := hjd
    have hi3 : i ≤ 3 := hij.trans hj
    interval_cases i <;> interval_cases j <;> simp_all <;> omega

private lemma knC4_not_distance_regular {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsDistanceRegular (KnC4 n) := by
  rintro ⟨_, hDR⟩
  let u₁ : Fin n × Fin 4 := (⟨0, by omega⟩, 0)
  let v₁ : Fin n × Fin 4 := (⟨1, by omega⟩, 0)
  let u₂ : Fin n × Fin 4 := (⟨0, by omega⟩, 0)
  let v₂ : Fin n × Fin 4 := (⟨0, by omega⟩, 1)
  have hd1 : (KnC4 n).dist u₁ v₁ = 1 := by
    rw [knC4_dist_eq]
    simp [u₁, v₁, exactDist, c4Dist]
  have hd2 : (KnC4 n).dist u₂ v₂ = 1 := by
    rw [knC4_dist_eq]
    simp [u₂, v₂, exactDist, c4Dist, c4Adj]
  have heq := hDR 1 1 1 u₁ v₁ u₂ v₂ hd1 hd2
  have hpos : 0 < Nat.card {w : Fin n × Fin 4 // (KnC4 n).dist u₁ w = 1 ∧ (KnC4 n).dist v₁ w = 1} := by
    rw [Nat.card_pos_iff]
    refine ⟨⟨⟨(⟨2, by omega⟩, 0), ?_⟩⟩, Finite.of_fintype _⟩
    rw [knC4_dist_eq, knC4_dist_eq]
    simp [u₁, v₁, exactDist, c4Dist]
  have hzero : Nat.card {w : Fin n × Fin 4 // (KnC4 n).dist u₂ w = 1 ∧ (KnC4 n).dist v₂ w = 1} = 0 := by
    haveI : IsEmpty {w : Fin n × Fin 4 // (KnC4 n).dist u₂ w = 1 ∧ (KnC4 n).dist v₂ w = 1} :=
      ⟨fun ⟨w, hw1, hw2⟩ => by
        rw [knC4_dist_eq] at hw1 hw2
        simp only [u₂, v₂, exactDist] at hw1 hw2
        by_cases h0 : (⟨0, by omega⟩ : Fin n) = w.1
        · simp only [h0, ↓reduceIte, zero_add] at hw1 hw2
          have hno : ∀ j : Fin 4, ¬ (c4Dist 0 j = 1 ∧ c4Dist 1 j = 1) := by decide
          exact hno w.2 ⟨hw1, hw2⟩
        · simp only [h0, ↓reduceIte] at hw1 hw2
          have hno : ∀ j : Fin 4, ¬ (1 + c4Dist 0 j = 1 ∧ 1 + c4Dist 1 j = 1) := by decide
          exact hno w.2 ⟨hw1, hw2⟩⟩
    exact Nat.card_of_isEmpty
  omega

theorem OMA.solution : type_of% @OMA.S_mo_167669.main := by
  intro n hn
  refine ⟨Fin n × Fin 4, inferInstance, KnC4 n, inferInstance,
    knC4_connected hn, knC4_regular hn, knC4_diam_eq hn,
    knC4_unimodal hn, knC4_not_distance_regular hn⟩
