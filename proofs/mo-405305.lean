import OMAStatements.S_mo_405305
import Mathlib
open OMA.S_mo_405305
variable {α : Type} [Fintype α] [DecidableEq α]
private theorem step_spec (S : Fam α) (x : Finset α) : x ∈ step S ↔ x ∈ S ∨ (∃ a ∈ S, Finset.univ \ a = x) ∨ ∃ a ∈ S, ∃ b, (b ∈ S ∧ Disjoint a b) ∧ a ∪ b = x := by simp only [step, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter]
private theorem sat (n : ℕ) (S : Fam α) (h : Fintype.card (Finset α) - S.card ≤ n) : S ⊆ close n S ∧ step (close n S) = close n S ∧ ∀ D, dyn D → (∀ b ∈ S, b ∈ D) → ∀ b ∈ close n S, b ∈ D := by
  have sub : S ⊆ step S := fun _ hx => (step_spec ..).2 (Or.inl hx)
  by_cases eq : step S = S
  · have hc : close n S = S := by cases n <;> simp [close, eq]
    rw [hc]
    exact ⟨Finset.Subset.rfl, eq, fun _ _ hd => hd⟩
  · have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, Ne.symm eq⟩)
    have bd := Finset.card_le_univ (step S)
    cases n with
    | zero => omega
    | succ k =>
      simp only [close, eq, if_false]
      obtain ⟨inc, fixpt, least⟩ := sat k (step S) (by omega)
      refine ⟨sub.trans inc, fixpt, fun D hd hs => least D hd ?_⟩
      intro x hx
      rcases (step_spec ..).1 hx with hx | ⟨a, ha, rfl⟩ | ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩
      · exact hs _ hx
      · exact hd.2.1 _ (hs _ ha)
      · exact hd.2.2 _ (hs _ ha) _ (hs _ hb) hab
termination_by n
theorem OMA.solution : type_of% @OMA.S_mo_405305.main := by
  intro α _ _ E a
  let S := insert (Finset.univ : Finset α) E
  let C := close (Fintype.card (Finset α) - S.card) S
  obtain ⟨inc, fixpt, least⟩ := sat (Fintype.card (Finset α) - S.card) S le_rfl
  change S ⊆ C at inc
  change step C = C at fixpt
  have dc : dyn (C : Set (Finset α)) := by
    refine ⟨inc (Finset.mem_insert_self ..), ?_, ?_⟩
    · intro b hb
      change _ ∈ C
      rw [← fixpt]
      exact (step_spec ..).2 (.inr (.inl ⟨b, hb, rfl⟩))
    · intro b hb c hc hd
      change _ ∈ C
      rw [← fixpt]
      exact (step_spec ..).2 (.inr (.inr ⟨b, hb, c, ⟨hc, hd⟩, rfl⟩))
  have iffC (b : Finset α) : b ∈ C ↔ generated E b := by
    constructor
    · intro hb D hd he
      apply least D hd _ b hb
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hd.1
      · exact he _ hx
    · intro hg
      exact hg _ dc (fun _ hx => inc (Finset.mem_insert_of_mem hx))
  change a ∈ C.filter _ ↔ _
  rw [Finset.mem_filter]
  change (a ∈ C ∧ a ≠ ∅ ∧ ∀ b ∈ C, b ≠ ∅ → ¬ b ⊂ a) ↔ _
  simp only [iffC]
