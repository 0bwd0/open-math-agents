import OMAStatements.S_oeis_a316589
import Mathlib

open OMA.S_oeis_a316589

private theorem uniq {n a b} (ha : Hits n a) (hb : Hits n b) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (hb.2 a h ha.1)
  · exact h
  · exact False.elim (ha.2 b h hb.1)

private theorem next_eq {p q : ℕ} (h : p < q) (hq : Qualifies q) (gap : ∀ n, p < n → n < q → ¬ Qualifies n) : nextCandidate p = q := by
  apply le_antisymm (Nat.sInf_le (s := {n | p < n ∧ Qualifies n}) ⟨h,hq⟩)
  apply le_csInf (s := {n : ℕ | p < n ∧ Qualifies n}) ⟨q,h,hq⟩
  intro n hn
  exact le_of_not_gt (fun hl => gap n hn.1 hl hn.2)

set_option maxRecDepth 20000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a316589.main := by
  constructor
  · intro p
    constructor
    · rintro ⟨hp, h, k, hk, ht, hnext⟩
      have ne : Set.Nonempty {n : ℕ | p < n ∧ Qualifies n} := by
        by_contra he
        have hz := Set.not_nonempty_iff_eq_empty.mp he
        simp [nextCandidate, hz] at h
      have hm := Nat.sInf_mem ne
      refine ⟨_,k,h,hp,hm.2.1,hk,ht,hnext,?_⟩
      intro n hn hl hqual
      exact hl.not_ge (Nat.sInf_le (s := {n | p < n ∧ Qualifies n}) ⟨hn,hqual⟩)
    · rintro ⟨q,k,h,hp,hq,hk,ht,hu,hgap⟩
      have he := next_eq h ⟨hq,k,hk,hu⟩ hgap
      exact ⟨hp,he ▸ h,k,hk,ht,he ▸ hu⟩
  · have h₁ : Hits 151 15 := by unfold Hits; decide +kernel
    have h₂ : Hits 157 36 := by unfold Hits; decide +kernel
    have h₃ : Hits 163 23 := by unfold Hits; decide +kernel
    have h₄ : Hits 149 23 := by unfold Hits; decide +kernel
    have mid : ∀ n : ℕ, 149 < n → n < 163 → n.Prime → n = 151 ∨ n = 157 := by
      intro n h j
      interval_cases n <;> decide
    have he : nextCandidate 149 = 163 := by
      apply next_eq (by decide) ⟨by decide,23,by decide,h₃⟩
      rintro n hn hl ⟨hp,k,hk,ht⟩
      rcases mid n hn hl hp with rfl|rfl
      · have := uniq ht h₁
        subst k
        exact (by decide : ¬ Nat.Prime 15) hk
      · have := uniq ht h₂
        subst k
        exact (by decide : ¬ Nat.Prime 36) hk
    refine ⟨?_,he,by decide,h₄,h₃,mid,by decide,h₁,by decide,h₂⟩
    unfold InSequence
    rw [he]
    exact ⟨by decide,by decide,23,by decide,h₄,h₃⟩
