import OMAStatements.S_mo_161089
import Mathlib

open OMA.S_mo_161089

theorem OMA.solution : type_of% @OMA.S_mo_161089.main := by
  intro a b ha hab p hp
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, A, B] at h₀ h₁ h₂
    by_cases hs : p 0 + p 1 = 0
    · constructor <;> linarith [hp 0, hp 1]
    · have hz : p 2 = b := by
        have he : (p 2 - b) * (p 0 + p 1) = 0 := by linarith only [h₂]
        exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hs)
      rw [hz] at h₀ h₁
      have hxy : p 0 * p 1 = 0 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg (hp 0) (hp 1)), mul_nonneg (hp 0) (hp 1)]
      rcases mul_eq_zero.mp hxy with hx | hy
      · rw [hx] at h₀
        exact ⟨hx, by simpa [ha.ne'] using h₀.symm⟩
      · rw [hy] at h₁
        exact ⟨by simpa [ha.ne'] using h₁.symm, hy⟩
  · rintro ⟨hx, hy⟩ i
    fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, A, B, hx, hy]
