import OMAStatements.S_arxiv_2109_08217
import Mathlib

open OMA.S_arxiv_2109_08217

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_08217.main := by
  intro F _ x hne hrec
  have hK_eq : ∀ n, K (x n) (x (n + 1)) = (x n + x (n + 2)) / x (n + 1) := by
    intro n
    have h0 := hne n
    have h1 := hne (n + 1)
    have hr := hrec n
    unfold K
    field_simp
    linear_combination -hr
  have hK_step : ∀ n, K (x (n + 1)) (x (n + 2)) = K (x n) (x (n + 1)) := by
    intro n
    rw [hK_eq n]
    have h1 := hne (n + 1)
    have h2 := hne (n + 2)
    have hr := hrec n
    unfold K
    field_simp
    linear_combination -hr
  have hK_const0 : ∀ n, K (x n) (x (n + 1)) = K (x 0) (x 1) := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih =>
      have h := hK_step k
      rw [show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by ring]
      rw [h, ih]
    | pred k ih =>
      have h := hK_step (-(k : ℤ) - 1)
      rw [show (-(k : ℤ) - 1) + 1 = -(k : ℤ) by ring,
          show (-(k : ℤ) - 1) + 2 = -(k : ℤ) + 1 by ring] at h
      rw [show (-(k : ℤ) - 1) + 1 = -(k : ℤ) by ring]
      rw [← h, ih]
  have hK_const : ∀ n, K (x n) (x (n + 1)) = K (x 1) (x 2) := by
    intro n
    rw [hK_const0 n, ← hK_const0 1]
    norm_num
  refine ⟨hK_const, ?_⟩
  intro n
  rw [← hK_const n, hK_eq n]
  have h1 := hne (n + 1)
  field_simp
  ring
