import OMAStatements.S_mo_18372

theorem OMA.solution : type_of% @OMA.S_mo_18372.main := by
  intro k d hd A B hA hB hdisj hne hcol
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hne ((Finset.card_eq_zero.mp hA).trans (Finset.card_eq_zero.mp hB).symm)
  have hAn : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBn : B.Nonempty := Finset.card_pos.mp (by omega)
  unfold OMA.S_mo_18372.col at hcol
  rw [dif_pos hAn, dif_pos hBn] at hcol
  set a := A.min' hAn with ha
  set b := B.min' hBn with hb
  have haA : a ∈ A := Finset.min'_mem A hAn
  have hbB : b ∈ B := Finset.min'_mem B hBn
  by_cases h1 : a.val + 1 ≤ d + 1
  · rw [if_pos h1] at hcol
    by_cases h2 : b.val + 1 ≤ d + 1
    · rw [if_pos h2] at hcol
      have hab : a = b := Fin.ext (by omega)
      rw [hab] at haA
      exact Finset.disjoint_left.mp hdisj haA hbB
    · rw [if_neg h2] at hcol; omega
  · rw [if_neg h1] at hcol
    by_cases h2 : b.val + 1 ≤ d + 1
    · rw [if_pos h2] at hcol; omega
    · have hsub : A ∪ B ⊆ Finset.univ.filter (fun x : Fin (2 * k + d) => d + 1 ≤ x.val) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Finset.mem_union.mp hx with hx | hx
        · have := Finset.min'_le A x hx
          rw [← ha] at this
          have := Fin.le_def.mp this
          omega
        · have := Finset.min'_le B x hx
          rw [← hb] at this
          have := Fin.le_def.mp this
          omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hA, hB] at hcard
      have hle : (Finset.univ.filter (fun x : Fin (2 * k + d) => d + 1 ≤ x.val)).card ≤
          2 * k + d - (d + 1) := by
        have := Finset.card_le_card_of_injOn (fun x : Fin (2 * k + d) => x.val)
          (s := Finset.univ.filter (fun x : Fin (2 * k + d) => d + 1 ≤ x.val))
          (t := Finset.Ico (d + 1) (2 * k + d))
          (fun x hx => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩)
          (fun x _ y _ e => Fin.ext e)
        simpa using this
      omega
