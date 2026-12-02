import OMAStatements.S_mo_279527
import Mathlib

open OMA.S_mo_279527 in
theorem OMA.solution : type_of% @OMA.S_mo_279527.main := by
  intro n hn w hw
  classical
  set S : Finset (Fin n → Fin 4) := Finset.univ.filter (fun f => ∀ b, ∃ x, f x = b) with hS
  have hne : S.Nonempty := by
    refine ⟨fun x => ⟨x.val % 4, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    rw [hS, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun b => ⟨⟨b.val, by omega⟩, ?_⟩⟩
    ext
    simp [Nat.mod_eq_of_lt b.isLt]
  obtain ⟨f, hfS, hmin⟩ := S.exists_min_image
    (fun g => ∑ d : Fin 4, (pileWeight w g d) ^ 2) hne
  have hsurj : ∀ b, ∃ x, f x = b := (Finset.mem_filter.1 hfS).2
  have hnn : ∀ g d, 0 ≤ pileWeight w g d := by
    intro g d
    unfold pileWeight
    apply Finset.sum_nonneg
    intro x _
    split_ifs
    · exact hw x
    · exact le_refl 0
  refine ⟨f, fun a b => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨c0, hc0⟩ := hsurj b
  have hsplit : ∀ (g : Fin n → Fin 4) (c : Fin n) (d : Fin 4), pileWeight w g d =
      (if g c = d then w c else 0) +
        ∑ x ∈ Finset.univ.erase c, (if g x = d then w x else 0) := by
    intro g c d
    unfold pileWeight
    exact (Finset.add_sum_erase _ (fun x => if g x = d then w x else 0) (Finset.mem_univ c)).symm
  -- a coin of positive weight in pile b
  obtain ⟨c, hcb, hcpos⟩ : ∃ c, f c = b ∧ 0 < w c := by
    by_contra hno
    push Not at hno
    have hzero : pileWeight w f b = 0 := by
      unfold pileWeight
      apply Finset.sum_eq_zero
      intro x _
      split_ifs with h
      · exact le_antisymm (hno x h) (hw x)
      · rfl
    have := hcon c0 hc0
    have := hnn f a
    have := hw c0
    linarith
  have hab : a ≠ b := by
    rintro rfl
    have := hcon c hcb
    linarith
  -- another coin in pile b
  have hother : ∃ c', c' ≠ c ∧ f c' = b := by
    by_contra hno
    push Not at hno
    have hzero : ∑ x ∈ Finset.univ.erase c, (if f x = b then w x else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [if_neg]
      exact fun h => hno x (Finset.ne_of_mem_erase hx) h
    have hWb := hsplit f c b
    rw [hzero, if_pos hcb, add_zero] at hWb
    have := hcon c hcb
    have := hnn f a
    linarith
  set f' := Function.update f c a with hf'
  have hW : ∀ d, pileWeight w f' d = pileWeight w f d + (if a = d then w c else 0)
      - (if b = d then w c else 0) := by
    intro d
    rw [hsplit f' c d, hsplit f c d]
    have hrest : ∑ x ∈ Finset.univ.erase c, (if f' x = d then w x else 0) =
        ∑ x ∈ Finset.univ.erase c, (if f x = d then w x else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hf', Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [hrest, hf', Function.update_self, hcb]
    ring
  have hf'S : f' ∈ S := by
    rw [hS, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun d => ?_⟩
    by_cases hda : d = a
    · exact ⟨c, by rw [hf', Function.update_self, hda]⟩
    by_cases hdb : d = b
    · obtain ⟨c', hc'c, hc'b⟩ := hother
      exact ⟨c', by rw [hf', Function.update_of_ne hc'c, hc'b, hdb]⟩
    · obtain ⟨x, hx⟩ := hsurj d
      have hxc : x ≠ c := by
        rintro rfl
        exact hdb (hx.symm.trans hcb)
      exact ⟨x, by rw [hf', Function.update_of_ne hxc, hx]⟩
  have hle := hmin f' hf'S
  have hdiff : ∑ d : Fin 4, (pileWeight w f' d) ^ 2 - ∑ d : Fin 4, (pileWeight w f d) ^ 2 =
      ((pileWeight w f' a) ^ 2 - (pileWeight w f a) ^ 2) +
        ((pileWeight w f' b) ^ 2 - (pileWeight w f b) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hab
    intro d _ hd
    rw [hW d, if_neg (Ne.symm hd.1), if_neg (Ne.symm hd.2)]
    ring
  have hWa : pileWeight w f' a = pileWeight w f a + w c := by
    rw [hW a, if_pos rfl, if_neg (Ne.symm hab)]; ring
  have hWb : pileWeight w f' b = pileWeight w f b - w c := by
    rw [hW b, if_neg hab, if_pos rfl]; ring
  rw [hWa, hWb] at hdiff
  have hlt := hcon c hcb
  nlinarith [mul_pos hcpos (sub_pos.2 hlt)]
