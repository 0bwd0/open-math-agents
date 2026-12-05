import OMAStatements.S_mo_20098
import Mathlib

/-!
Closure under subsets clearly gives closure under erasing one element. Conversely, by induction
on the cardinality of `G`: a proper subset `H` of `G` misses some `e ∈ G`, so `H ⊆ G.erase e`,
which is a smaller member of the family.
-/

theorem OMA.solution : type_of% @OMA.S_mo_20098.main := by
  intro n d F
  constructor
  · intro h
    have key : ∀ (k : ℕ) (G : Finset (OMA.S_mo_20098.Edge n d)), G.card = k → G ∈ F →
        ∀ H ⊆ G, H ∈ F := by
      intro k
      induction k with
      | zero =>
        intro G hk hG H hH
        have hG0 : G = ∅ := Finset.card_eq_zero.mp hk
        rw [hG0] at hH hG
        rw [Finset.subset_empty.mp hH]
        exact hG
      | succ k ih =>
        intro G hk hG H hH
        by_cases hHG : H = G
        · rw [hHG]
          exact hG
        · obtain ⟨e, heG, heH⟩ : ∃ e ∈ G, e ∉ H := by
            by_contra hcon
            exact hHG (Finset.Subset.antisymm hH fun e he =>
              Classical.byContradiction fun heH => hcon ⟨e, he, heH⟩)
          refine ih (G.erase e) ?_ (h G hG e heG) H ?_
          · have hc := Finset.card_erase_of_mem heG
            omega
          · intro x hx
            exact Finset.mem_erase.mpr ⟨fun hxe => heH (hxe ▸ hx), hH hx⟩
    intro G hG H hH
    exact key G.card G rfl hG H hH
  · intro h G hG e _
    exact h G hG _ (Finset.erase_subset e G)
