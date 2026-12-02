import OMAStatements.S_mo_18372
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_18372.main := by
  intro k d hd A B hA hB hAB hne
  unfold OMA.S_mo_18372.col
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    apply absurd _ hne
    rw [Finset.card_eq_zero] at hA hB
    rw [hA, hB]
  have hAn : A.Nonempty := by
    rw [← Finset.card_pos]; omega
  have hBn : B.Nonempty := by
    rw [← Finset.card_pos]; omega
  rw [dif_pos hAn, dif_pos hBn]
  have hab : A.min' hAn ≠ B.min' hBn := by
    intro h
    exact Finset.disjoint_left.mp hAB (Finset.min'_mem A hAn) (h ▸ Finset.min'_mem B hBn)
  have hab' : (A.min' hAn).val ≠ (B.min' hBn).val := fun h => hab (Fin.ext h)
  split_ifs with h1 h2 h2
  · omega
  · omega
  · omega
  · intro _
    have hU : (A ∪ B).card = 2 * k := by
      rw [Finset.card_union_of_disjoint hAB]; omega
    have hsub : ∀ x ∈ A ∪ B, d + 1 ≤ x.val := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · have := Finset.min'_le A x hx
        have : (A.min' hAn).val ≤ x.val := this
        omega
      · have := Finset.min'_le B x hx
        have : (B.min' hBn).val ≤ x.val := this
        omega
    have hle : (A ∪ B).card ≤ (Finset.range (2 * k - 1)).card := by
      apply Finset.card_le_card_of_injOn (fun x => x.val - (d + 1))
      · intro x hx
        have := hsub x hx
        have := x.isLt
        simp only [Finset.coe_range, Set.mem_Iio]
        omega
      · intro x hx y hy hxy
        have := hsub x hx
        have := hsub y hy
        simp only at hxy
        exact Fin.ext (by omega)
    rw [Finset.card_range] at hle
    omega
