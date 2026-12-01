import Mathlib

/-!
# Choosing a base where a given digit of a given number appears the most times
[Source](https://mathoverflow.net/questions/120593)
-/

namespace OMA.S_mo_120593

/-- An explicit `O(√n)`-sized set of candidate bases `b ≥ 2` guaranteed to contain a base
maximizing the number of occurrences of digit `d` in the base-`b` expansion of `n`. -/
def candidateBases (n d : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (Nat.sqrt n) ∪ {n, n + 1, n - d, n / d - 1}).filter (2 ≤ ·)

theorem main :
    ∀ n ≥ 1, ∀ d : ℕ,
      (candidateBases n d).card ≤ Nat.sqrt n + 3 ∧
      (∀ b ∈ candidateBases n d, 2 ≤ b) ∧
      ∃ b' ∈ candidateBases n d,
        ∀ b ≥ 2, (Nat.digits b n).count d ≤ (Nat.digits b' n).count d := by
  sorry

end OMA.S_mo_120593
