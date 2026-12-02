import OMAStatements.S_mo_91066
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_91066.main := by
  intro n w F h
  by_cases hF : ([] : List (OMA.S_mo_91066.AB ⊕ Fin n)) ∈ F
  · have hm : (OMA.S_mo_91066.AB.b :: (List.replicate 1 OMA.S_mo_91066.AB.a ++ [OMA.S_mo_91066.AB.b]))
        ∈ OMA.S_mo_91066.phi w '' {u | ∀ f ∈ F, ¬ f <:+: u} := by
      rw [h]; exact ⟨1, le_rfl, rfl⟩
    obtain ⟨u, hu, _⟩ := hm
    exact hu [] hF (List.nil_infix (l := u))
  · have hm : OMA.S_mo_91066.phi w [] ∈ OMA.S_mo_91066.phi w '' {u | ∀ f ∈ F, ¬ f <:+: u} := by
      refine ⟨[], ?_, rfl⟩
      intro f hf hi
      rw [List.infix_nil] at hi
      subst hi
      exact hF hf
    rw [h] at hm
    obtain ⟨m, _, hm⟩ := hm
    simp [OMA.S_mo_91066.phi] at hm
