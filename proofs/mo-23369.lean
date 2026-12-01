import OMAStatements.S_mo_23369
import Mathlib

open OMA.S_mo_23369 Set

theorem OMA.solution : type_of% @OMA.S_mo_23369.main := by
  intro X Y _ _ q hcont hsurj hopen I
  classical
  let f : (I → X) → (I → Y) := fun x => q ∘ x
  have hf_cont : Continuous f := continuous_pi fun i => hcont.comp (continuous_apply i)
  have hf_surj : Function.Surjective f := fun y =>
    ⟨fun i => (hsurj (y i)).choose, funext fun i => (hsurj (y i)).choose_spec⟩
  have hf_open : IsOpenMap f := by
    intro U hU
    rw [isOpen_pi_iff]
    rintro y ⟨x, hxU, rfl⟩
    obtain ⟨s, u, hu, hsub⟩ := isOpen_pi_iff.1 hU x hxU
    refine ⟨s, fun i => q '' u i, fun i hi => ⟨hopen _ (hu i hi).1, ⟨x i, (hu i hi).2, rfl⟩⟩, ?_⟩
    intro z hz
    have hex : ∀ i : I, ∃ a : X, (i ∈ s → a ∈ u i) ∧ q a = z i := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨a, ha, hqa⟩ := hz i hi
        exact ⟨a, fun _ => ha, hqa⟩
      · obtain ⟨a, hqa⟩ := hsurj (z i)
        exact ⟨a, fun h => (hi h).elim, hqa⟩
    refine ⟨fun i => (hex i).choose, hsub fun i hi => (hex i).choose_spec.1 hi,
      funext fun i => (hex i).choose_spec.2⟩
  exact hf_open.isQuotientMap hf_cont hf_surj
