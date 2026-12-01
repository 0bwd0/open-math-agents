import OMAStatements.S_mo_462751
import Mathlib

open OMA.S_mo_462751

private theorem nbrg_necessary_bound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n k ℓ : ℕ} (h : IsNBRGWith G n k ℓ) (hn : 0 < n) (h2k : n ≤ 2 * k + 1) :
    (n - k - 1) * (2 * ℓ + 3) + k * (ℓ + 1) ≤ (n - 1) * k := by
  classical
  have hcard_cn : ∀ u w : V,
      Fintype.card (G.commonNeighbors u w) = (G.neighborFinset u ∩ G.neighborFinset w).card := by
    intro u w
    rw [← Set.toFinset_card]
    congr 1
    ext x
    simp [SimpleGraph.mem_commonNeighbors, SimpleGraph.mem_neighborFinset]
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; exact hn)
  obtain ⟨v⟩ := hne
  let N : Finset V := G.neighborFinset v
  let M : Finset V := Finset.univ \ insert v N
  have hvN : v ∉ N := by simp [N]
  have hN_card : N.card = k := by
    simpa [N, SimpleGraph.card_neighborFinset_eq_degree] using h.regular v
  have hins_card : (insert v N).card = k + 1 := by
    rw [Finset.card_insert_of_notMem hvN, hN_card]
  have hk_lt_n : k + 1 ≤ n := by
    rw [← hins_card, ← h.card, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hM_card : M.card = n - k - 1 := by
    have hsub : insert v N ⊆ Finset.univ := Finset.subset_univ _
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_univ, h.card, hins_card] at hsd
    dsimp [M]
    omega
  have hNM_disj : Disjoint N M := by
    rw [Finset.disjoint_left]
    intro x hxN hxM
    simp [M, hxN] at hxM
  have hu_bound : ∀ u ∈ N, (G.neighborFinset u ∩ M).card + ℓ + 1 ≤ k := by
    intro u hu
    have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
    have hcn : ℓ ≤ (G.neighborFinset u ∩ N).card := by
      have h1 := h.of_adj v u hvu
      rw [hcard_cn, Finset.inter_comm] at h1
      exact h1
    have hpart : G.neighborFinset u = insert v ((G.neighborFinset u ∩ N) ∪ (G.neighborFinset u ∩ M)) := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, M, Finset.mem_sdiff,
        Finset.mem_univ, true_and, not_or]
      constructor
      · intro hz
        by_cases hzv : z = v
        · left; exact hzv
        · right
          by_cases hzN : z ∈ N
          · left; exact ⟨hz, hzN⟩
          · right; exact ⟨hz, hzv, hzN⟩
      · rintro (hzv | ⟨hz, _⟩ | ⟨hz, _⟩)
        · rw [hzv]
          exact (SimpleGraph.mem_neighborFinset G u v).mpr hvu.symm
        · exact hz
        · exact hz
    have hv_not : v ∉ (G.neighborFinset u ∩ N) ∪ (G.neighborFinset u ∩ M) := by
      simp [hvN, M]
    have hdisj : Disjoint (G.neighborFinset u ∩ N) (G.neighborFinset u ∩ M) :=
      hNM_disj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hdeg : (G.neighborFinset u).card = k := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using h.regular u
    rw [hpart, Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj] at hdeg
    omega
  have hw_bound : ∀ w ∈ M, 2 * ℓ + 3 ≤ (G.neighborFinset w ∩ N).card + k := by
    intro w hw
    have hw_not_ins : w ∉ insert v N := (Finset.mem_sdiff.mp hw).2
    have hwv : w ≠ v := by
      intro heq
      exact hw_not_ins (by simp [heq])
    have hwN : w ∉ N := by
      intro hmem
      exact hw_not_ins (Finset.mem_insert_of_mem hmem)
    have hnotadj_vw : ¬ G.Adj v w := by
      intro hadj
      exact hwN ((SimpleGraph.mem_neighborFinset G v w).mpr hadj)
    have hpart : G.neighborFinset w = (G.neighborFinset w ∩ N) ∪ (G.neighborFinset w ∩ M) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, M, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Finset.mem_insert, not_or]
      constructor
      · intro hz
        have hzv : z ≠ v := by
          intro hzv
          rw [hzv] at hz
          exact hnotadj_vw ((SimpleGraph.mem_neighborFinset G w v).mp hz).symm
        by_cases hzN : z ∈ N
        · left; exact ⟨hz, hzN⟩
        · right; exact ⟨hz, hzv, hzN⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hdisj : Disjoint (G.neighborFinset w ∩ N) (G.neighborFinset w ∩ M) :=
      hNM_disj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hdeg : (G.neighborFinset w).card = k := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using h.regular w
    rw [hpart, Finset.card_union_of_disjoint hdisj] at hdeg
    have hsubM : G.neighborFinset w ∩ M ⊆ M.erase w := by
      intro z hz
      rw [Finset.mem_erase]
      rw [Finset.mem_inter] at hz
      refine ⟨?_, hz.2⟩
      intro hzw
      rw [hzw] at hz
      exact (G.notMem_neighborFinset_self w) hz.1
    have hcardM : (G.neighborFinset w ∩ M).card ≤ M.card - 1 := by
      calc (G.neighborFinset w ∩ M).card ≤ (M.erase w).card := Finset.card_le_card hsubM
        _ = M.card - 1 := Finset.card_erase_of_mem hw
    have hM_pos : 1 ≤ M.card := Finset.card_pos.mpr ⟨w, hw⟩
    have hpos : 0 < (G.neighborFinset w ∩ N).card := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have huN : u ∈ N := (Finset.mem_inter.mp hu).2
    have hwu : G.Adj w u := (SimpleGraph.mem_neighborFinset G w u).mp (Finset.mem_inter.mp hu).1
    have huw : G.Adj u w := hwu.symm
    have hcn : ℓ ≤ (G.neighborFinset u ∩ G.neighborFinset w).card := by
      have h1 := h.of_adj u w huw
      rw [hcard_cn] at h1
      exact h1
    have hsub_cn : G.neighborFinset u ∩ G.neighborFinset w ⊆
        (G.neighborFinset w ∩ N).erase u ∪ (G.neighborFinset u ∩ M).erase w := by
      intro z hz
      rw [Finset.mem_inter] at hz
      have hzu : z ≠ u := by
        intro hzu
        rw [hzu] at hz
        exact (G.notMem_neighborFinset_self u) hz.1
      have hzw : z ≠ w := by
        intro hzw
        rw [hzw] at hz
        exact (G.notMem_neighborFinset_self w) hz.2
      have hzv : z ≠ v := by
        intro hzv
        rw [hzv] at hz
        exact hnotadj_vw ((SimpleGraph.mem_neighborFinset G w v).mp hz.2).symm
      rw [Finset.mem_union]
      by_cases hzN : z ∈ N
      · left
        exact Finset.mem_erase.mpr ⟨hzu, Finset.mem_inter.mpr ⟨hz.2, hzN⟩⟩
      · right
        have hzM : z ∈ M := by
          simp [M, hzv, hzN]
        exact Finset.mem_erase.mpr ⟨hzw, Finset.mem_inter.mpr ⟨hz.1, hzM⟩⟩
    have hw_mem : w ∈ G.neighborFinset u ∩ M :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u w).mpr huw, hw⟩
    have hcard_cn_le : (G.neighborFinset u ∩ G.neighborFinset w).card ≤
        ((G.neighborFinset w ∩ N).card - 1) + ((G.neighborFinset u ∩ M).card - 1) := by
      calc (G.neighborFinset u ∩ G.neighborFinset w).card
          ≤ ((G.neighborFinset w ∩ N).erase u ∪ (G.neighborFinset u ∩ M).erase w).card :=
            Finset.card_le_card hsub_cn
        _ ≤ ((G.neighborFinset w ∩ N).erase u).card + ((G.neighborFinset u ∩ M).erase w).card :=
            Finset.card_union_le _ _
        _ = ((G.neighborFinset w ∩ N).card - 1) + ((G.neighborFinset u ∩ M).card - 1) := by
            rw [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hw_mem]
    have hpos_uM : 1 ≤ (G.neighborFinset u ∩ M).card := Finset.card_pos.mpr ⟨w, hw_mem⟩
    have hub := hu_bound u huN
    omega
  have hdouble :
      ∑ u ∈ N, (G.neighborFinset u ∩ M).card = ∑ w ∈ M, (G.neighborFinset w ∩ N).card := by
    have hL : ∀ u ∈ N, (G.neighborFinset u ∩ M).card =
        ∑ w ∈ M, if G.Adj u w then 1 else 0 := by
      intro u _
      rw [← Finset.card_filter]
      congr 1
      ext w
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    have hR : ∀ w ∈ M, (G.neighborFinset w ∩ N).card =
        ∑ u ∈ N, if G.Adj u w then 1 else 0 := by
      intro w _
      rw [← Finset.card_filter]
      congr 1
      ext u
      simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
  have hsum_N : (∑ u ∈ N, (G.neighborFinset u ∩ M).card) + N.card * (ℓ + 1) ≤ N.card * k := by
    have h1 := Finset.sum_le_sum (fun u hu => hu_bound u hu)
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
    nlinarith
  have hsum_M : M.card * (2 * ℓ + 3) ≤ (∑ w ∈ M, (G.neighborFinset w ∩ N).card) + M.card * k := by
    have h1 := Finset.sum_le_sum (fun w hw => hw_bound w hw)
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
    nlinarith
  rw [hN_card] at hsum_N
  rw [hM_card, ← hdouble] at hsum_M
  have hcomb : (n - k - 1) * (2 * ℓ + 3) + k * (ℓ + 1) ≤ k * k + (n - k - 1) * k := by omega
  have hmul : k * k + (n - k - 1) * k = (n - 1) * k := by
    rw [← Nat.add_mul]
    congr 1
    omega
  omega

theorem OMA.solution : type_of% @OMA.S_mo_462751.main := by
  refine ⟨?_, ?_⟩
  · intro V _ G _ n k ℓ h hn h2k
    exact nbrg_necessary_bound G h hn h2k
  · intro V _ G _ h
    have hbound := nbrg_necessary_bound G h (by omega) (by omega)
    omega
