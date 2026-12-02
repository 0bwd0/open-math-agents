import OMAStatements.S_mo_178711
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178711.main) := by
  intro h
  have hv : ∀ y : Fin 2 → ℝ, OMA.S_mo_178711.value 2 1 y = 2 := by
    intro y
    unfold OMA.S_mo_178711.value
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))]
    · simp
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hS.2
      simp [Finset.filter_singleton]
  have h1 := h 2 1 le_rfl (by norm_num) ![0, 1]
    ⟨by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢, by
      intro i
      fin_cases i <;> simp⟩
    (fun y _ => by rw [hv, hv])
  have h2 : ((Finset.univ : Finset (Fin 2)).image ![(0:ℝ), 1]).card = 2 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
  rw [h2] at h1
  omega
