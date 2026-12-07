import OMAStatements.S_mo_435179
import Mathlib

lemma h435179_key {L : Type*} [HeytingAlgebra L] (w u y : L) :
    y ⊓ (u ⊔ uᶜ) ≤ w ↔ y ≤ (u ⇨ w) ⊓ (uᶜ ⇨ w) := by
  rw [inf_sup_left, sup_le_iff, le_inf_iff, le_himp_iff, le_himp_iff]

theorem OMA.solution : type_of% @OMA.S_mo_435179.main := by
  intro L _ w
  constructor
  · intro hD a
    set X := (aᶜ ⇨ w) ⊓ ((aᶜ)ᶜ ⇨ w) with hX
    have hv := hD (w ⊔ X) le_sup_left ⟨[aᶜᶜ], by
      intro u hu
      simp only [List.mem_singleton] at hu
      subst hu
      rw [compl_compl_compl], by
      simp only [List.foldr_cons, List.foldr_nil, inf_top_eq]
      apply le_antisymm
      · apply le_inf _ inf_le_right
        rw [h435179_key, compl_compl_compl]
        apply le_inf
        · apply sup_le
          · exact le_himp_iff.mpr inf_le_left
          · exact inf_le_right
        · apply sup_le
          · exact le_himp_iff.mpr inf_le_left
          · exact inf_le_left
      · exact inf_le_inf_right _ le_sup_left⟩
    rw [← hv]
    exact le_sup_right
  · intro hR v hwv ⟨us, hreg, heq⟩
    have key : ∀ us : List L, (∀ u ∈ us, (uᶜ)ᶜ = u) →
        ∀ y, y ⊓ us.foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤ ≤ w → y ≤ w := by
      intro us
      induction us with
      | nil => intro _ y hy; simpa using hy
      | cons u rest ih =>
        intro hr y hy
        apply ih (fun u hu => hr u (List.mem_cons_of_mem _ hu))
        simp only [List.foldr_cons] at hy
        have h1 : (y ⊓ rest.foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤) ⊓ (u ⊔ uᶜ) ≤ w := by
          calc _ = y ⊓ ((u ⊔ uᶜ) ⊓ rest.foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤) := by
                rw [inf_assoc, inf_comm (rest.foldr _ _)]
            _ ≤ w := hy
        rw [h435179_key] at h1
        refine h1.trans ?_
        have := hR u
        rw [hr u List.mem_cons_self] at this
        rw [inf_comm]
        exact this
    exact le_antisymm (key us hreg v (heq ▸ inf_le_left)) hwv
