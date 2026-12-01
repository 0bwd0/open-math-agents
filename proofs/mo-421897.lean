import OMAStatements.S_mo_421897
import Mathlib
open OMA.S_mo_421897
private theorem spec {n k : ℕ} (ps : List (P n)) (r : Finset (E n)) (b : ℕ) (hb : b ≤ n.factorial) : cost k ps r ≤ b ↔ ∃ s ⊆ ps.toFinset, s.card ≤ b ∧ covers k s r := by
  induction ps generalizing r b with
  | nil =>
    constructor
    · intro h
      by_cases hr : r = ∅
      · subst r
        exact ⟨∅, by simp, by simp, by simp [covers]⟩
      · simp [cost, hr] at h
        omega
    · rintro ⟨s, hs, hb', hc⟩
      by_cases hr : r = ∅
      · simp [cost, hr]
      · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hr
        obtain ⟨q, hq, _⟩ := hc e he
        have := hs hq
        simp at this
  | cons p ps ih =>
    simp only [cost, min_le_iff, List.toFinset_cons]
    constructor
    · rintro (h | h)
      · obtain ⟨s, hs, hb', hc⟩ := (ih r b hb).mp h
        exact ⟨s, hs.trans (Finset.subset_insert ..), hb', hc⟩
      · let r' := r.filter fun e => !(near k p e)
        obtain ⟨s, hs, hc, hw⟩ := (ih r' (b-1) (by omega)).mp (by dsimp [r']; omega)
        refine ⟨insert p s, Finset.insert_subset_insert _ hs, by have := Finset.card_insert_le p s; omega, ?_⟩
        intro e he
        by_cases hp : near k p e = true
        · exact ⟨p,by simp,hp⟩
        · obtain ⟨q,hq,hh⟩ := hw e (by simp [r',he,hp])
          exact ⟨q,Finset.mem_insert_of_mem hq,hh⟩
    · rintro ⟨s,hs,hb',hc⟩
      by_cases hp : p ∈ s
      · right
        have hh := Finset.card_pos.mpr ⟨p,hp⟩
        suffices H : cost k ps (r.filter fun e => !(near k p e)) ≤ b-1 by omega
        apply (ih _ (b-1) (by omega)).mpr
        refine ⟨s.erase p, ?_, ?_, ?_⟩
        · intro q hq
          exact (Finset.mem_insert.mp (hs (Finset.mem_of_mem_erase hq))).resolve_left (Finset.ne_of_mem_erase hq)
        · rw [Finset.card_erase_of_mem hp]
          omega
        · intro e he
          obtain ⟨her,hn⟩ := Finset.mem_filter.mp he
          obtain ⟨q,hq,hnear⟩ := hc e her
          exact ⟨q,Finset.mem_erase.mpr ⟨by rintro rfl; simp [hnear] at hn,hq⟩,hnear⟩
      · left
        apply (ih r b hb).mpr
        exact ⟨s,fun q hq => (Finset.mem_insert.mp (hs hq)).resolve_left (by rintro rfl; contradiction),hb',hc⟩
theorem OMA.solution : type_of% @OMA.S_mo_421897.main := by
  intro n k hn hk ps hps
  have full : covers k Finset.univ (pairs n) := by
    intro ⟨x,y⟩ he
    have hxy : x ≠ y := (Finset.mem_filter.mp he).2
    let z : Fin n := ⟨if x.val = 0 then 1 else x.val-1, by split <;> omega⟩
    have hxz : x ≠ z := by intro H; have H' := congrArg Fin.val H; dsimp [z] at H'; split at H' <;> omega
    refine ⟨Equiv.swap y z, Finset.mem_univ _, ?_⟩
    simp only [near, decide_eq_true_eq, Equiv.swap_apply_of_ne_of_ne hxy hxz, Equiv.swap_apply_left]
    dsimp [Nat.dist,z]; split <;> omega
  have card : (Finset.univ : Finset (P n)).card = n.factorial := by simp [P, Fintype.card_perm]
  have H := (spec (k := k) ps (pairs n) n.factorial le_rfl).mpr ⟨Finset.univ,by rw [hps],card.le,full⟩
  obtain ⟨s,hs,hc,hw⟩ := (spec ps (pairs n) _ H).mp le_rfl
  have lower (t : Finset (P n)) (ht : covers k t (pairs n)) : cost k ps (pairs n) ≤ t.card := (spec ps _ _ (card ▸ Finset.card_le_card (Finset.subset_univ t))).mpr ⟨t,by rw [hps]; exact Finset.subset_univ _,le_rfl,ht⟩
  refine ⟨⟨s,hw,le_antisymm hc (lower s hw)⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact lower t ht
