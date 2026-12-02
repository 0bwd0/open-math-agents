import OMAStatements.S_mo_343150
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343150.main := by
  intro M _ _ hK
  obtain ⟨F, hF⟩ := hK
  have key : ∀ g : M, ∃ p : F × F, (p.1 : M) * g = p.2 := by
    intro g
    obtain ⟨s, hs⟩ := hF ![1, g]
    obtain ⟨u, hu, h1⟩ := hs 0
    obtain ⟨v, hv, h2⟩ := hs 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have hus : u * s = 1 := by
      apply mul_left_cancel (a := s)
      rw [← mul_assoc, ← h1, one_mul, mul_one]
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ?_⟩
    simp only
    rw [h2, ← mul_assoc, hus, one_mul]
  choose p hp using key
  refine Finite.of_injective p ?_
  intro g g' h
  have e1 := hp g
  have e2 := hp g'
  rw [h] at e1
  exact mul_left_cancel (e1.trans e2.symm)
