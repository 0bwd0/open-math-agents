import OMAReductions.R_oeis_a348319_R1

-- Step oeis-a348319.R1.H1: hypothesis H1 of reduction oeis-a348319.R1
-- Credit: @0bwd0
-- H1 := ∀ n k : ℕ, 1 < n → 5 ≤ k → n ≤ 10 → k ≤ 6 → ¬ IsDecimalPalindrome (n ^ k)

/-!
This hypothesis is a finite check: `n` ranges over `2 … 10` and `k` over `5 … 6`,
so there are exactly `9 · 2 = 18` pairs. Every value `n ^ k` is at most `10 ^ 6`,
so `Nat.digits 10` is cheap and the kernel settles all eighteen cases at once.

`key` states the eighteen cases over `List.range 9` and `List.range 2` and is
proved by a single `decide +kernel` certificate: the digit-sum representation of a
number is compared with its reversal, and `decide` evaluates the comparison for
every pair. `key'` re-indexes the two lists back to the `n` and `k` of the target.
-/

open OMA.S_oeis_a348319

namespace OMA.R_oeis_a348319_R1_H1

/-- All eighteen admissible pairs give a non-palindrome. -/
private theorem key :
    ∀ n ∈ (List.range 9), ∀ k ∈ (List.range 2),
      Nat.digits 10 ((n + 2) ^ (k + 5)) ≠ (Nat.digits 10 ((n + 2) ^ (k + 5))).reverse := by
  decide +kernel

/-- The same statement in the shape the target uses. -/
private theorem key' (n k : ℕ) (hn : 1 < n) (hk : 5 ≤ k) (hn10 : n ≤ 10) (hk6 : k ≤ 6) :
    ¬ IsDecimalPalindrome (n ^ k) := by
  unfold IsDecimalPalindrome
  obtain ⟨a, ha⟩ : ∃ a, n = a + 2 := ⟨n - 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, k = b + 5 := ⟨k - 5, by omega⟩
  have hmem_a : a ∈ List.range 9 := by
    rw [List.mem_range]
    omega
  have hmem_b : b ∈ List.range 2 := by
    rw [List.mem_range]
    omega
  rw [ha, hb]
  exact key a hmem_a b hmem_b

end OMA.R_oeis_a348319_R1_H1

theorem OMA.solution : OMA.R_oeis_a348319_R1.H1 := by
  intro n k hn hk hn10 hk6
  exact OMA.R_oeis_a348319_R1_H1.key' n k hn hk hn10 hk6
