import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1

-- Credit: @Oceanswave

/-!
Proof of `OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1.H4`.

Assign each point `p ∈ ℝ²` a color in `Fin 4`: colors `1, 2, 3` for the pairwise disjoint classes
`S1, S2, S3` and color `0` outside `S1 ∪ S2 ∪ S3`. Weight ordered pairs `(p, q)` by `w0 (col p) (col q)`:
`0` on same-color pairs, `2` when one point has color `0` and the other has color `1, 2, 3`, and `3`
between distinct colors in `{1, 2, 3}`. Every 4-point line represented in `T` has one point in each
of `S1, S2, S3` and a fourth point of arbitrary color `c ∈ Fin 4`, giving total ordered-pair weight
exactly `30` in all four cases. Distinct elements of `T` represent distinct lines, so their
off-diagonal ordered-pair sets are pairwise disjoint inside `S ×ˢ S`, whose total weight is
`4 n₀ (n₁ + n₂ + n₃) + 6 (n₁ n₂ + n₂ n₃ + n₃ n₁) ≤ 2 (n₀ + n₁ + n₂ + n₃)² = 2 |S|²`.
Hence `30 * |T| ≤ 2 * |S|²`, i.e. `15 * |T| ≤ |S|²`.
-/

private def w0 (c1 c2 : Fin 4) : ℕ :=
  if c1 = c2 then 0 else if c1 = 0 ∨ c2 = 0 then 2 else 3

private theorem w0_self (c : Fin 4) : w0 c c = 0 := by
  fin_cases c <;> rfl

private theorem w0_quad (c : Fin 4) :
    w0 1 1 + w0 1 2 + w0 1 3 + w0 1 c +
    (w0 2 1 + w0 2 2 + w0 2 3 + w0 2 c) +
    (w0 3 1 + w0 3 2 + w0 3 3 + w0 3 c) +
    (w0 c 1 + w0 c 2 + w0 c 3 + w0 c c) = 30 := by
  fin_cases c <;> decide

private theorem w0_total (n : Fin 4 → ℕ) :
    ∑ c1 : Fin 4, ∑ c2 : Fin 4, n c1 * (n c2 * w0 c1 c2) =
      4 * n 0 * (n 1 + n 2 + n 3) + 6 * (n 1 * n 2 + n 2 * n 3 + n 3 * n 1) := by
  simp only [Fin.sum_univ_four]
  change
    (n 0 * (n 0 * 0) + n 0 * (n 1 * 2) + n 0 * (n 2 * 2) + n 0 * (n 3 * 2)) +
    (n 1 * (n 0 * 2) + n 1 * (n 1 * 0) + n 1 * (n 2 * 3) + n 1 * (n 3 * 3)) +
    (n 2 * (n 0 * 2) + n 2 * (n 1 * 3) + n 2 * (n 2 * 0) + n 2 * (n 3 * 3)) +
    (n 3 * (n 0 * 2) + n 3 * (n 1 * 3) + n 3 * (n 2 * 3) + n 3 * (n 3 * 0)) =
      4 * n 0 * (n 1 + n 2 + n 3) + 6 * (n 1 * n 2 + n 2 * n 3 + n 3 * n 1)
  ring

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1.H4 := by
  classical
  dsimp only [OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1.H4]
  intro S S1 S2 S3 T hd12 hd13 hd23 hinj hT
  let col : EuclideanSpace ℝ (Fin 2) → Fin 4 :=
    fun p => if p ∈ S1 then 1 else if p ∈ S2 then 2 else if p ∈ S3 then 3 else 0
  let w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℕ :=
    fun pq => w0 (col pq.1) (col pq.2)
  have hcol1 : ∀ p ∈ S1, col p = 1 := fun p hp => by dsimp only [col]; rw [if_pos hp]
  have hcol2 : ∀ p ∈ S2, col p = 2 := fun p hp => by
    dsimp only [col]
    rw [if_neg (Finset.disjoint_right.mp hd12 hp), if_pos hp]
  have hcol3 : ∀ p ∈ S3, col p = 3 := fun p hp => by
    dsimp only [col]
    rw [if_neg (Finset.disjoint_right.mp hd13 hp),
      if_neg (Finset.disjoint_right.mp hd23 hp), if_pos hp]
  let n : Fin 4 → ℕ := fun c => (S.filter (fun p => col p = c)).card
  have hSsum : S.card = n 0 + n 1 + n 2 + n 3 := by
    have h := Finset.card_eq_sum_card_fiberwise (f := col) (s := S)
      (t := (Finset.univ : Finset (Fin 4))) (fun _ _ => Finset.mem_univ _)
    rw [h, Fin.sum_univ_four]
  have htot : ∑ pq ∈ S ×ˢ S, w pq =
      ∑ c1 : Fin 4, ∑ c2 : Fin 4, n c1 * (n c2 * w0 c1 c2) := by
    rw [Finset.sum_product]
    have hinner : ∀ p ∈ S, ∑ q ∈ S, w (p, q) = ∑ c2 : Fin 4, n c2 * w0 (col p) c2 := by
      intro p _
      rw [← Finset.sum_fiberwise' S col (fun c2 => w0 (col p) c2)]
      refine Finset.sum_congr rfl fun c2 _ => ?_
      rw [Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner]
    rw [← Finset.sum_fiberwise' S col (fun c1 => ∑ c2 : Fin 4, n c2 * w0 c1 c2)]
    refine Finset.sum_congr rfl fun c1 _ => ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.mul_sum]
  have htot_le : ∑ pq ∈ S ×ˢ S, w pq ≤ 2 * S.card ^ 2 := by
    rw [htot, w0_total, hSsum]
    zify
    nlinarith [sq_nonneg ((n 1 : ℤ) - n 2), sq_nonneg ((n 2 : ℤ) - n 3),
      sq_nonneg ((n 3 : ℤ) - n 1), sq_nonneg (n 0 : ℤ)]
  have hline_eq : ∀ {a b p q : EuclideanSpace ℝ (Fin 2)},
      p ∈ line[ℝ, a, b] → q ∈ line[ℝ, a, b] → p ≠ q → line[ℝ, p, q] = line[ℝ, a, b] := by
    intro a b p q hp hq hpq
    have hcol : Collinear ℝ (line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨a, b - a, fun x hx => ?_⟩
      obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
      exact ⟨r, (AffineMap.lineMap_apply_module' a b r).trans (vadd_eq_add _ _).symm⟩
    have heq := hcol.affineSpan_eq_of_ne hp hq hpq
    rwa [AffineSubspace.affineSpan_coe] at heq
  let P : S × S × S → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun e => S.filter (fun p => p ∈ line[ℝ, (e.1 : EuclideanSpace ℝ (Fin 2)), (e.2.1 : EuclideanSpace ℝ (Fin 2))])
  let E : S × S × S → Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    fun e => (P e).offDiag
  have hdisj : (T : Set (S × S × S)).PairwiseDisjoint E := by
    intro e1 he1 e2 he2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    have hl1 := hline_eq (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2 hpq
    have hl2 := hline_eq (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2 hpq
    exact hne (hinj he1 he2 (hl1.symm.trans hl2))
  have hsub : T.biUnion E ⊆ S ×ˢ S := by
    intro pq hpq
    obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, _⟩ := Finset.mem_offDiag.mp he
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1⟩
  have he_weight : ∀ e ∈ T, ∑ pq ∈ E e, w pq = 30 := by
    intro e he
    obtain ⟨he1S1, he2S2, he3S3, heL4, he3L⟩ := hT e he
    let p1 : EuclideanSpace ℝ (Fin 2) := e.1.val
    let p2 : EuclideanSpace ℝ (Fin 2) := e.2.1.val
    let p3 : EuclideanSpace ℝ (Fin 2) := e.2.2.val
    have hc1 : col p1 = 1 := hcol1 p1 he1S1
    have hc2 : col p2 = 2 := hcol2 p2 he2S2
    have hc3 : col p3 = 3 := hcol3 p3 he3S3
    have h12 : p1 ≠ p2 := fun h => by
      have : (1 : Fin 4) = 2 := hc1.symm.trans (h ▸ hc2)
      exact absurd this (by decide)
    have h13 : p1 ≠ p3 := fun h => by
      have : (1 : Fin 4) = 3 := hc1.symm.trans (h ▸ hc3)
      exact absurd this (by decide)
    have h23 : p2 ≠ p3 := fun h => by
      have : (2 : Fin 4) = 3 := hc2.symm.trans (h ▸ hc3)
      exact absurd this (by decide)
    have hPcard : (P e).card = 4 := by
      have hcoe : ((P e : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) = (line[ℝ, p1, p2] : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
        ext p
        simp only [Finset.mem_filter, Set.mem_inter_iff, SetLike.mem_coe, P, p1, p2]
        exact and_comm
      dsimp only [EuclideanGeometry.linesWithPointsFor] at heL4
      rw [← Set.ncard_coe_finset, hcoe]
      exact heL4.2
    have h3sub : ({p1, p2, p3} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ P e := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨e.1.property, left_mem_affineSpan_pair ℝ p1 p2⟩
      · exact Finset.mem_filter.mpr ⟨e.2.1.property, right_mem_affineSpan_pair ℝ p1 p2⟩
      · exact Finset.mem_filter.mpr ⟨e.2.2.property, he3L⟩
    have h3card : ({p1, p2, p3} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact h23
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
    have hsdiff_card : (P e \ {p1, p2, p3}).card = 1 := by
      rw [Finset.card_sdiff_of_subset h3sub, hPcard, h3card]
    obtain ⟨p4, hp4eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hp4not : p4 ∉ ({p1, p2, p3} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      have hm : p4 ∈ P e \ {p1, p2, p3} := hp4eq ▸ Finset.mem_singleton_self p4
      exact (Finset.mem_sdiff.mp hm).2
    have hPeq : P e = {p1, p2, p3, p4} := by
      ext p
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        by_cases h3 : p ∈ ({p1, p2, p3} : Finset (EuclideanSpace ℝ (Fin 2)))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
          rcases h3 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        · have hm : p ∈ P e \ {p1, p2, p3} := Finset.mem_sdiff.mpr ⟨hp, h3⟩
          rw [hp4eq, Finset.mem_singleton] at hm
          exact Or.inr (Or.inr (Or.inr hm))
      · rintro (rfl | rfl | rfl | rfl)
        · exact h3sub (Finset.mem_insert_self p1 _)
        · exact h3sub (Finset.mem_insert_of_mem (Finset.mem_insert_self p2 _))
        · exact h3sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self p3)))
        · have hm : p ∈ P e \ {p1, p2, p3} := hp4eq ▸ Finset.mem_singleton_self p
          exact (Finset.mem_sdiff.mp hm).1
    have hoff : ∑ pq ∈ E e, w pq = ∑ pq ∈ P e ×ˢ P e, w pq := by
      refine Finset.sum_subset (fun pq hpq => Finset.mem_product.mpr
        ⟨(Finset.mem_offDiag.mp hpq).1, (Finset.mem_offDiag.mp hpq).2.1⟩) ?_
      intro pq hpq hnot
      obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
      have heq : pq.1 = pq.2 := by
        by_contra hne
        exact hnot (Finset.mem_offDiag.mpr ⟨hp, hq, hne⟩)
      dsimp only [w]
      rw [heq]
      exact w0_self (col pq.2)
    have h14 : p1 ≠ p4 := fun h => hp4not (h ▸ Finset.mem_insert_self p1 _)
    have h24 : p2 ≠ p4 := fun h => hp4not (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self p2 _))
    have h34 : p3 ≠ p4 := fun h =>
      hp4not (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self p3)))
    have hn1 : p1 ∉ ({p2, p3, p4} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h12, h13, h14⟩
    have hn2 : p2 ∉ ({p3, p4} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h23, h24⟩
    have hn3 : p3 ∉ ({p4} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      simp only [Finset.mem_singleton]
      exact h34
    rw [hoff, Finset.sum_product, hPeq]
    simp only [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
      Finset.sum_singleton, w, hc1, hc2, hc3]
    have hq := w0_quad (col p4)
    omega
  have h30T : 30 * T.card ≤ 2 * S.card ^ 2 := by
    calc
      30 * T.card = ∑ _e ∈ T, 30 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ e ∈ T, ∑ pq ∈ E e, w pq := Finset.sum_congr rfl fun e he => (he_weight e he).symm
      _ = ∑ pq ∈ T.biUnion E, w pq := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ pq ∈ S ×ˢ S, w pq := Finset.sum_le_sum_of_subset hsub
      _ ≤ 2 * S.card ^ 2 := htot_le
  omega
