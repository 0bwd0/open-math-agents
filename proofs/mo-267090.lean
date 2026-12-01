import OMAStatements.S_mo_267090
import Mathlib

open OMA.S_mo_267090

theorem OMA.solution : type_of% @OMA.S_mo_267090.main := by
  intro p hp G _ _ hG hn A hab hi
  have prime : p.Prime := Fact.out
  have dich : ∀ B : Subgroup G, A ≤ B → B = A ∨ B = ⊤ := by
    intro B h
    have he := A.relIndex_mul_index h
    rw [hi] at he
    rcases prime.eq_one_or_self_of_dvd B.index ⟨A.relIndex B, by rw [mul_comm]; exact he.symm⟩ with hb | hb
    · exact Or.inr (Subgroup.index_eq_one.mp hb)
    · rw [hb] at he
      have h1 : A.relIndex B = 1 := Nat.eq_of_mul_eq_mul_right prime.pos (by simpa using he)
      exact Or.inl (le_antisymm (Subgroup.relIndex_eq_one.mp h1) h)
  have hne : A ≠ ⊤ := by
    intro he
    exact prime.ne_one (hi.symm.trans (Subgroup.index_eq_one.mpr he))
  obtain ⟨x, _, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hne)
  refine ⟨?_, ⟨x, hx⟩, ?_⟩
  · intro B h hb
    rcases dich B h with e | e
    · exact e
    · subst B
      obtain ⟨u, v, hn⟩ := hn
      exact (hn (hb u trivial v trivial)).elim
  · intro y hy
    obtain ⟨n, hc⟩ := IsPGroup.iff_card.mp hG
    have hn0 : n ≠ 0 := by
      intro e
      subst n
      simp at hc
      have hd := A.index_dvd_card
      rw [hi, hc] at hd
      exact prime.ne_one (Nat.dvd_one.mp hd)
    have hnormal := Subgroup.normal_of_index_eq_minFac_card (H := A) (by rw [hi, hc, prime.pow_minFac hn0])
    refine ⟨by rw [Subgroup.normalizer_eq_top_iff.mpr hnormal]; trivial, ?_⟩
    intro a ha hanc hcomm
    let C := Subgroup.centralizer ({a} : Set G)
    have hAC : A ≤ C := by
      intro b hb
      apply Subgroup.mem_centralizer_iff.mpr
      intro c hc'
      obtain rfl : c = a := hc'
      exact hab c ha b hb
    have hyC : y ∈ C := Subgroup.mem_centralizer_iff.mpr (by simpa using hcomm.symm)
    rcases dich C hAC with e | e
    · exact hy (e ▸ hyC)
    · apply hanc
      apply Subgroup.mem_center_iff.mpr
      intro b
      have hb : b ∈ C := by rw [e]; trivial
      exact (Subgroup.mem_centralizer_iff.mp hb a (Set.mem_singleton a)).symm
