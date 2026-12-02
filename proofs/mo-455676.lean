import OMAStatements.S_mo_455676
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455676.main := by
  intro m n child
  dsimp
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (fun i => child i = true)
  have hp (i : Fin m) : (¬ child i = true) ↔ child i = false := by cases child i <;> simp
  simp only [hp, Finset.card_univ, Fintype.card_fin] at h
  refine ⟨h, ?_⟩
  intro hn
  rw [h]
  omega
