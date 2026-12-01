import OMAStatements.S_mo_75176
import Mathlib

open OMA.S_mo_75176

private theorem upper (m n : ℕ) : hypergeom m n ≤ (4*n+1)^m := by
  unfold hypergeom
  calc
    _ ≤ ∑ k ∈ Finset.range (min m n + 1), (4*n)^k * m.choose k := by
      apply Finset.sum_le_sum
      intro k _
      calc
        _ ≤ (m.choose k * n^k) * 4^k := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.choose_le_pow n k)) (Nat.centralBinom_le_four_pow k)
        _ = _ := by rw [mul_pow]; ring
    _ ≤ ∑ k ∈ Finset.range (m+1), (4*n)^k * m.choose k := by
      apply Finset.sum_le_sum_of_subset
      apply Finset.range_mono
      omega
    _ = _ := by simp [add_pow]

theorem OMA.solution : type_of% @OMA.S_mo_75176.main := by
  intro m n _ _
  apply le_min (upper m n)
  have h : hypergeom m n = hypergeom n m := by simp [hypergeom, min_comm, mul_comm]
  rw [h]
  exact upper n m
