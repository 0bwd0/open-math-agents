import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2_H2_R3
-- Credit: @Oceanswave

/-!
Double counting ordered pairs on four-point lines: each line `L ∈ A` contains exactly 4
points of `S`, giving `4 * 4 - 4 = 12` ordered distinct pairs in `P L := (S.filter (· ∈ L)).offDiag`.
Because two distinct points determine a unique affine line, the sets `P L` are pairwise disjoint
subsets of `S.offDiag`, yielding `12 * A.card ≤ S.offDiag.card = S.card * (S.card - 1)`.
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2_H2_R3.H2 := by
  classical
  intro S A hA
  let P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) →
      Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hPcard : ∀ L ∈ A, (P L).card = 12 := by
    intro L hL
    have hL' := hA L hL
    dsimp only [EuclideanGeometry.linesWithPointsFor] at hL'
    have hset : ((S.filter (fun p => p ∈ L) : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) =
        (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext p
      simp only [Finset.mem_filter, Set.mem_inter_iff, SetLike.mem_coe]
      exact and_comm
    have hcard4 : (S.filter (fun p => p ∈ L)).card = 4 := by
      rw [← Set.ncard_coe_finset, hset]
      exact hL'.2
    dsimp only [P]
    rw [Finset.offDiag_card, hcard4]
  have hdisj :
      (A : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint P := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (P L₁) (P L₂)
    rw [Finset.disjoint_left]
    intro pq hpq₁ hpq₂
    obtain ⟨hp₁, hq₁, hpq⟩ := Finset.mem_offDiag.mp hpq₁
    obtain ⟨hp₂, hq₂, _⟩ := Finset.mem_offDiag.mp hpq₂
    have h1mem := hA L₁ (Finset.mem_coe.mp hL₁)
    have h2mem := hA L₂ (Finset.mem_coe.mp hL₂)
    dsimp only [EuclideanGeometry.linesWithPointsFor] at h1mem h2mem
    obtain ⟨⟨a₁, _, b₁, _, _, hL₁eq⟩, _⟩ := h1mem
    obtain ⟨⟨a₂, _, b₂, _, _, hL₂eq⟩, _⟩ := h2mem
    have heq₁ : affineSpan ℝ ({pq.1, pq.2} : Set (EuclideanSpace ℝ (Fin 2))) = L₁ := by
      rw [← hL₁eq]
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne
        (by rw [hL₁eq]; exact (Finset.mem_filter.mp hp₁).2)
        (by rw [hL₁eq]; exact (Finset.mem_filter.mp hq₁).2) hpq
    have heq₂ : affineSpan ℝ ({pq.1, pq.2} : Set (EuclideanSpace ℝ (Fin 2))) = L₂ := by
      rw [← hL₂eq]
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne
        (by rw [hL₂eq]; exact (Finset.mem_filter.mp hp₂).2)
        (by rw [hL₂eq]; exact (Finset.mem_filter.mp hq₂).2) hpq
    exact hne (heq₁.symm.trans heq₂)
  have hsub : A.biUnion P ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr
      ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  calc
    12 * A.card = A.card * 12 := mul_comm _ _
    _ = ∑ _L ∈ A, 12 := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ L ∈ A, (P L).card := Finset.sum_congr rfl (fun L hL => (hPcard L hL).symm)
    _ = (A.biUnion P).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := by rw [Finset.offDiag_card]
    _ = S.card * (S.card - 1) := by rw [Nat.mul_sub, mul_one]
