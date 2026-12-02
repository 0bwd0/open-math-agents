import OMAStatements.S_mo_176749
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176749.main) := by
  intro h
  obtain ⟨F, O, G, hF, -, hd⟩ := h Unit Bool (fun b => if b then Set.univ else ∅)
    (fun b => by cases b <;> simp)
    (by ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨true, by simp⟩)
    2 (by norm_num) (by simp)
  have hsub : {i | () ∈ F i} ⊆ {true} := by
    intro i hi
    cases i with
    | true => rfl
    | false =>
      have := (hF false).2.2.2.2.2
      have h1 := (hF false).2.2.2.1
      have h2 := (hF false).2.2.2.2.1
      have : () ∈ (if false = true then (Set.univ : Set Unit) else ∅) := this (h2 (h1 hi))
      simp at this
  have := Set.ncard_le_ncard hsub (Set.finite_singleton true)
  have h2 := hd ()
  rw [Set.ncard_singleton] at this
  omega
