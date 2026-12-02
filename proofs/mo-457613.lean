import OMAStatements.S_mo_457613
import Mathlib

open OMA.S_mo_457613 in
theorem OMA.solution : type_of% @OMA.S_mo_457613.main := by
  have hs : ∀ H n, gamma H (n+1) = ∑ K ∈ Finset.range (H / 2 + 1), gamma K n * gamma (H - K) n :=
    fun H n => rfl
  have h0 : ∀ n, gamma 0 n = 1 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [hs]; simp [ih]
  have h1 : ∀ n, (gamma 1 n : ℚ) = 1 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [hs]; simp [h0, ih]
  have h2 : ∀ n, (gamma 2 n : ℚ) = n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [hs]; simp [Finset.sum_range_succ, h0]; rw [ih, h1]; ring
  have h3 : ∀ n, (gamma 3 n : ℚ) = ((n : ℚ) - 1) * n / 2 := by
    intro n; induction n with
    | zero => simp; rfl
    | succ n ih => rw [hs]; simp [Finset.sum_range_succ, h0]; rw [ih, h1, h2]; ring
  have h4 : ∀ n, (gamma 4 n : ℚ) = ((n : ℚ) - 1) ^ 2 * n / 2 := by
    intro n; induction n with
    | zero => simp; rfl
    | succ n ih => rw [hs]; simp [Finset.sum_range_succ, h0]; rw [ih, h1, h2, h3]; ring
  have h5 : ∀ n, (gamma 5 n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 1) ^ 2 * n / 4 := by
    intro n; induction n with
    | zero => simp; rfl
    | succ n ih => rw [hs]; simp [Finset.sum_range_succ, h0]; rw [ih, h1, h2, h3, h4]; ring
  have h6 : ∀ n, (gamma 6 n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 1) * n * (8 * (n : ℚ) ^ 2 - 21 * n + 11) / 40 := by
    intro n; induction n with
    | zero => simp; rfl
    | succ n ih => rw [hs]; simp [Finset.sum_range_succ, h0]; rw [ih, h1, h2, h3, h4, h5]; ring
  have h7 : ∀ n, (gamma 7 n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 1) * n * (14 * (n : ℚ) ^ 3 - 69 * (n : ℚ) ^ 2 + 100 * n - 37) / 120 := by
    intro n; induction n with
    | zero => simp; rfl
    | succ n ih => rw [hs]; simp [Finset.sum_range_succ, h0]; rw [ih, h1, h2, h3, h4, h5, h6]; ring
  refine ⟨?_, fun n => ⟨h1 n, h2 n, h3 n, h4 n, h5 n, h6 n, h7 n⟩⟩
  decide
