import OMAStatements.S_mo_220857
import Mathlib

open OMA.S_mo_220857

theorem OMA.solution : type_of% @OMA.S_mo_220857.main := by
  classical
  intro n N K hn hK hKN c p r hr
  let d := fun i => dist (c i) p
  have ch (t : ℝ) (s : Finset (Fin N)) : s ∈ choices c p r K t ↔
      ((∀ i ∈ s, d i ≤ t) ∧ s.card = K) ∧ Separated c r s := by
    simp [choices, Finset.mem_powersetCard, Finset.subset_iff, d]
  have atLevel (a : Finset (Fin N)) (ha : a.Nonempty) (hk : a.card = K) (hp : Separated c r a) :
      a.sup' ha d ∈ levels c p r K := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' ha d
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he.symm⟩, a, (ch _ _).mpr ⟨⟨?_, hk⟩, hp⟩⟩
    intro j hj
    exact Finset.le_sup' d hj
  constructor
  · constructor
    · rintro ⟨t, ht⟩
      obtain ⟨s, hs⟩ := (Finset.mem_filter.mp ht).2
      exact ⟨s, ((ch _ _).mp hs).1.2, ((ch _ _).mp hs).2⟩
    · rintro ⟨a, hk, hp⟩
      have ha := Finset.card_pos.mp (show 0 < a.card by omega)
      exact ⟨_, atLevel a ha hk hp⟩
  · intro h
    dsimp only
    have ht := (levels c p r K).min'_mem h
    refine ⟨(Finset.mem_filter.mp ht).2, ?_⟩
    intro s hs
    obtain ⟨⟨hb, hk⟩, hp⟩ := (ch _ _).mp hs
    have hne := Finset.card_pos.mp (show 0 < s.card by omega)
    refine ⟨hne, hk, hp, le_antisymm (Finset.sup'_le hne d hb) ?_, ?_⟩
    · exact Finset.min'_le _ _ (atLevel s hne hk hp)
    · intro a ha hka hpa
      exact Finset.min'_le _ _ (atLevel a ha hka hpa)
