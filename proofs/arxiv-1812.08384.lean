import OMAStatements.S_arxiv_1812_08384

open OMA.S_arxiv_1812_08384

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_08384.main := by
  constructor
  · let S (n : ℕ) := ∑ i ∈ Finset.range (n + 1), (i + 2) / 2
    have hs (n : ℕ) : (n + 1) / 2 ≤ S n := by
      have h := Finset.single_le_sum (f := fun i : ℕ => (i + 2) / 2)
        (fun i _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_self n))
      change (n + 2) / 2 ≤ S n at h
      omega
    have hc (n : ℕ) : 4 * (S n - (n + 1) / 2) =
        (n + 1) ^ 2 + if n % 2 = 0 then 3 else 0 := by
      induction n using Nat.twoStepInduction with
      | zero => norm_num [S, Finset.sum_range_succ]
      | one => norm_num [S, Finset.sum_range_succ]
      | more n ih _ =>
        have hstep : S (n + 2) = S n + n + 3 := by
          dsimp only [S]
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          omega
        have hsub : S (n + 2) - (n + 2 + 1) / 2 =
            (S n - (n + 1) / 2) + (n + 2) := by
          have := hs n
          omega
        have hpar : (n + 2) % 2 = n % 2 := by omega
        rw [hsub, Nat.mul_add, ih, hpar]
        split <;> ring
    exact fun n _ => hc n
  · intro t r s ht
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [j, h, Int.cast_neg] <;>
      field_simp <;> ring
