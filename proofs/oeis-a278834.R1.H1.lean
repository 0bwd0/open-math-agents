import OMAReductions.R_oeis_a278834_R1

-- Step oeis-a278834.R1.H1: hypothesis H1 of reduction oeis-a278834.R1
-- Credit: @0bwd0
-- H1 := ∀ n : ℕ, n ≤ 25 → v n ≤ 92

/-!
This hypothesis is a finite check: `n` ranges over `0 … 25`, so there are exactly
twenty-six values. `Nat.fib 25 = 75025`, so every value of `Nat.digits 10` that
occurs here has at most five digits and `v n` stays far below `92`.

`key` states the twenty-six cases over `List.range 26` and is proved by a single
`decide +kernel` certificate; `key'` re-indexes the list back to the `n` of the
target.
-/

open OMA.S_oeis_a278834

namespace OMA.R_oeis_a278834_R1_H1

/-- All twenty-six values satisfy the bound. -/
private theorem key :
    ∀ n ∈ (List.range 26), ((Nat.digits 10 (Nat.fib n)).sum : ℤ) - n ≤ 92 := by
  decide +kernel

/-- The same statement in the shape the target uses. -/
private theorem key' (n : ℕ) (hn : n ≤ 25) : v n ≤ 92 := by
  have hmem : n ∈ List.range 26 := by
    rw [List.mem_range]
    omega
  exact key n hmem

end OMA.R_oeis_a278834_R1_H1

theorem OMA.solution : OMA.R_oeis_a278834_R1.H1 := by
  intro n hn
  exact OMA.R_oeis_a278834_R1_H1.key' n hn
