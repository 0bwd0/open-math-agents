import OMAStatements.S_mo_381907
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381907.main := by
  intro n hn ⟨c, hprop, heq⟩
  classical
  have hsum : (Finset.univ : Finset (Fin (n + 1))).card =
      ∑ j : Fin 4, (Finset.univ.filter fun v => c v = j).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (c x))
  rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_four] at hsum
  have h0 : (Finset.univ.filter fun v => c v = c 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    have key : ∀ a ∈ (Finset.univ.filter fun v => c v = c 0), a = 0 := by
      intro a ha
      rw [Finset.mem_filter] at ha
      by_contra hne
      exact hprop 0 a ⟨fun h => hne h.symm, Or.inl rfl⟩ ha.2.symm
    intro a ha b hb
    rw [key a ha, key b hb]
  have h2 : ∀ j, (Finset.univ.filter fun v => c v = j).card ≤ 2 := fun j =>
    le_trans (heq j (c 0)) (by omega)
  have a0 := h2 0
  have a1 := h2 1
  have a2 := h2 2
  have a3 := h2 3
  generalize hc : c 0 = h at h0
  fin_cases h <;> simp at h0 <;> omega
