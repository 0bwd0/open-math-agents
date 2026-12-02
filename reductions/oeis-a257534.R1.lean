import OMAStatements.S_oeis_a257534
import Mathlib

/-! OEIS A257534 conjectures that `74`, `74476` and `74474476` are the only numbers `n` for
which both `n` and `n ^ 2` have all decimal digits in `[4, 7]` with both `4` and `7` present.

We split the statement into a finite range `n <= 46`, where no number has both a digit `4` and a
digit `7` (the smallest such number is `47`), and the open range `46 < n`, which is the
conjecture itself. -/

open OMA.S_oeis_a257534

namespace OMA.R_oeis_a257534_R1

/-- The finite range `n <= 46`: below `47` no number has both a digit `4` and a digit `7`, so
neither side of the equivalence ever holds. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 46 → ((P1 n ∧ P1 (n ^ 2)) ↔ n ∈ ({74, 74476, 74474476} : Finset ℕ))

/-- The open range `46 < n`: the conjecture that the three listed terms are the only terms. -/
def H2 : Prop :=
  ∀ n : ℕ, 46 < n → ((P1 n ∧ P1 (n ^ 2)) ↔ n ∈ ({74, 74476, 74474476} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257534.main := by
  intro h1 h2 n
  by_cases hn : n ≤ 46
  · exact h1 n hn
  · exact h2 n (by omega)

end OMA.R_oeis_a257534_R1
