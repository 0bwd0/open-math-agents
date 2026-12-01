import OMAStatements.S_mo_227767
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_227767.main := by
  rintro ⟨C, hC, hRD⟩
  let r : ℝ := (C + 1) / (4 * C)
  have hC0 : 0 < C := by linarith
  have hr0 : 0 < r := by
    dsimp [r]
    positivity
  have hrhalf : r < (1 / 2 : ℝ) := by
    dsimp [r]
    field_simp
    nlinarith
  have hrquarter : (1 / 4 : ℝ) < r := by
    dsimp [r]
    field_simp
    nlinarith
  have hrinv : 1 / (2 * C) < r := by
    dsimp [r]
    field_simp
    nlinarith
  have hmid : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hball : OMA.S_mo_227767.ballVol (1 / 2 : ℝ) r = 2 * r := by
    unfold OMA.S_mo_227767.ballVol
    have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) + r := by linarith
    have h2 : (1 : ℝ) ≥ (1 / 2 : ℝ) + r := by linarith
    have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) - r := by linarith
    rw [min_eq_right h2, max_eq_right h3]
    have h4 : (0 : ℝ) ≤ (1 / 2 + r) - (1 / 2 - r) := by linarith
    rw [max_eq_right h4]
    ring
  have hball2 : OMA.S_mo_227767.ballVol (1 / 2 : ℝ) (2 * r) = 1 := by
    unfold OMA.S_mo_227767.ballVol
    have h1 : (1 : ℝ) ≤ (1 / 2 : ℝ) + 2 * r := by linarith
    have h2 : (1 / 2 : ℝ) - 2 * r ≤ (0 : ℝ) := by linarith
    rw [min_eq_left h1, max_eq_left h2]
    norm_num
  have hineq := hRD (1 / 2) hmid r hr0 hrhalf
  rw [hball, hball2] at hineq
  have : 1 < C * (2 * r) := by
    rw [show 2 * r = (C + 1) / (2 * C) by dsimp [r]; ring]
    field_simp
    nlinarith
  linarith
