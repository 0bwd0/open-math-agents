import OMAStatements.S_mo_230428
import Mathlib

open OMA.S_mo_230428

theorem OMA.solution : type_of% @OMA.S_mo_230428.main := by
  intro K _ _ m n hm hn s
  constructor
  · simp [Trial, Grid, Fintype.card_prod, Fintype.card_perm]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨(factors s t).1, (factors s t).2, t.1, (Finset.mem_filter.mp ht).2⟩
  · rintro ⟨a, b, σ, h⟩
    by_cases hzero : ∀ p, s (σ p) = 0
    · let q : Grid m n := (⟨0, hm⟩, ⟨0, hn⟩)
      refine ⟨(σ, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro p
      simp [factors, hzero]
    · push_neg at hzero
      obtain ⟨q, hq⟩ := hzero
      have hprod : a q.1 * b q.2 ≠ 0 := by
        rw [← h q]
        exact hq
      have ha : a q.1 ≠ 0 := left_ne_zero_of_mul hprod
      have hb : b q.2 ≠ 0 := right_ne_zero_of_mul hprod
      refine ⟨(σ, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro p
      change s (σ p) = s (σ (p.1, q.2)) * (s (σ (q.1, p.2)) / s (σ q))
      rw [h q] at hq
      simp only [h]
      field_simp [ha, hb]
