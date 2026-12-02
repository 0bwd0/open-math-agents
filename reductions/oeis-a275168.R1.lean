import OMAStatements.S_oeis_a275168
import Mathlib

open OMA.S_oeis_a275168

namespace OMA.R_oeis_a275168_R1

/-- Finite, computationally checkable part of the conjecture: among `n <= 182842` exactly
150 positive integers fail to be of the form `x ^ 3 + 3 * y ^ 2 + z ^ 2`, and `182842`
itself is such an exception. -/
def H1 : Prop :=
  Set.ncard {n : ℕ | 0 < n ∧ ¬ Rep n ∧ n ≤ 182842} = 150 ∧ ¬ Rep 182842

/-- The infinite tail of the conjecture: every integer larger than the conjectured largest
exception `182842` is representable as `x ^ 3 + 3 * y ^ 2 + z ^ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 182842 < n → Rep n

/-- The finite count together with the tail bound give the full statement: the tail shows
that every exception is `<= 182842`, so the set of exceptions is exactly the bounded one. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275168.main := by
  rintro ⟨hcount, hrep⟩ htail
  refine ⟨?_, hrep, htail⟩
  have hsub : {n : ℕ | 0 < n ∧ ¬ Rep n} ⊆ {n : ℕ | 0 < n ∧ ¬ Rep n ∧ n ≤ 182842} := by
    intro n hn
    refine ⟨hn.1, hn.2, ?_⟩
    by_contra hle
    exact hn.2 (htail n (Nat.lt_of_not_le hle))
  have heq : {n : ℕ | 0 < n ∧ ¬ Rep n} = {n : ℕ | 0 < n ∧ ¬ Rep n ∧ n ≤ 182842} := by
    refine Set.Subset.antisymm hsub ?_
    intro n hn
    exact ⟨hn.1, hn.2.1⟩
  rw [heq]
  exact hcount

end OMA.R_oeis_a275168_R1
