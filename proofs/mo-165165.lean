import OMAStatements.S_mo_165165
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165165.main) := by
  intro H
  obtain ⟨p, b, h, j, c₀, c₁, n, q, ⟨x,y,hxy⟩, hsos, hdec, rfl, rfl⟩ :=
    H 0 1 (by norm_num) (by norm_num)
  have hn (s t : ℝ) : 0 ≤ p s t := by
    rw [hsos]
    exact Finset.sum_nonneg fun r _ => sq_nonneg _
  have h1 := hn 1 0
  have h2 := hn 0 1
  rw [hdec] at h1 h2
  simp at h1 h2
  have hc : c₁ = 0 := by linarith
  exact hxy (by simp [hdec, hc])
