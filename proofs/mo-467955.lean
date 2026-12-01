import OMAStatements.S_mo_467955
import Mathlib
open Finset OMA.S_mo_467955

theorem OMA.solution : type_of% @OMA.S_mo_467955.main := by
  classical
  constructor
  · intro k hk
    refine ⟨?_, ?_, ?_⟩
    · calc
        _ ≤ (univ : Finset (Finset (Fin (2*k)))).card := card_le_card (filter_subset _ _)
        _ = _ := by simp
    · intro Y hY
      let a (i : Fin (2*k)) := (Y.filter (fun s => i ∈ s)).card
      have count : ∑ i, a i = ∑ s ∈ Y, s.card := by
        simp only [a, card_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro s hs
        rw [← card_filter]
        congr 1
        ext i
        simp
      have lower : k * Y.card ≤ ∑ i, a i := by
        rw [count]
        calc
          _ = ∑ s ∈ Y, k := by simp [Nat.mul_comm]
          _ ≤ _ := sum_le_sum fun s hs => (mem_filter.mp (hY hs)).2
      have pos : (univ : Finset (Fin (2*k))).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
      have avg : (∑ _i : Fin (2*k), Y.card) ≤ ∑ i, 2 * a i := by
        rw [← mul_sum]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        nlinarith
      obtain ⟨i,hi,hi'⟩ := exists_le_of_sum_le pos avg
      refine ⟨i, hi, ?_⟩
      have eq : Y ∩ block k i = Y.filter (fun s => i ∈ s) := by
        ext s
        simp only [mem_inter, block, mem_filter]
        exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hY h.1,h.2⟩⟩
      rw [eq]
      change Y.card ≤ 100 * a i
      omega
    · intro J h
      by_contra! hsmall
      let s := univ \ J
      have hcard : s.card = 2*k - J.card := by simp [s, card_sdiff_of_subset]
      have hs : s ∈ base k := mem_filter.mpr ⟨mem_univ _, by omega⟩
      obtain ⟨i, hi, hsi⟩ := h s hs
      have his := (mem_filter.mp hsi).2
      exact (mem_sdiff.mp his).2 hi
  · intro α ι _ _ X I F d _ hpartial hfreq
    let P (Y : Finset α) := ∀ i ∈ I, (Y ∩ F i).card ≤ 1
    let pool := X.powerset.filter P
    have h0 : ∅ ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [P]⟩
    obtain ⟨Y, hY, hmax⟩ := exists_max_image pool Finset.card ⟨_, h0⟩
    obtain ⟨hsub,hpack⟩ := mem_filter.mp hY
    have hYX := mem_powerset.mp hsub
    obtain ⟨i,hi,hcount⟩ := hpartial Y hYX
    have hone := hpack i hi
    have hsize : Y.card ≤ 100 := by omega
    let N (x : α) := I.filter fun j => x ∈ F j
    refine ⟨Y.biUnion N, ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨x,_,hx⟩ := mem_biUnion.mp hj
      exact (mem_filter.mp hx).1
    · calc
        _ ≤ ∑ x ∈ Y, (N x).card := card_biUnion_le
        _ ≤ ∑ _x ∈ Y, d := sum_le_sum fun x hx => hfreq x (hYX hx)
        _ = Y.card*d := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hsize
    · intro x hx
      by_contra! hmiss
      have hxY : x ∉ Y := by
        intro hxY
        obtain ⟨j,hj,hh⟩ := hpartial {x} (singleton_subset_iff.mpr hx)
        by_cases hxj : x ∈ F j
        · exact hmiss j (mem_biUnion.mpr ⟨x,hxY,mem_filter.mpr ⟨hj,hxj⟩⟩) hxj
        · simp [hxj] at hh
      have hnew : insert x Y ∈ pool := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hYX), ?_⟩
        intro j hj
        by_cases hxj : x ∈ F j
        · have hem : Y ∩ F j = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro y hy
            obtain ⟨hyY,hyj⟩ := mem_inter.mp hy
            exact hmiss j (mem_biUnion.mpr ⟨y,hyY,mem_filter.mpr ⟨hj,hyj⟩⟩) hxj
          simp [insert_inter_of_mem, hxj, hem]
        · simpa [insert_inter_of_notMem, hxj] using hpack j hj
      have hm := hmax _ hnew
      rw [card_insert_of_notMem hxY] at hm
      omega
