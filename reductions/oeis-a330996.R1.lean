import OMAStatements.S_oeis_a330996
import Mathlib

/-!
# A330996: splitting the monotonicity of p(n)/q(n) into a bounded range and a tail

The conjecture of A330996 says that `p n / q n` is nondecreasing for `n > 5`, where
`p` is the partition function A000041 and `q` the strict partition function A000009.

`H1` is the statement on the small finite range `6 ≤ n ≤ 10`, where the partition
counts are tiny and every rational comparison is checkable by evaluation, and `H2`
is the remaining tail `n > 10`. The reduction `main` is a pure case split on
`n ≤ 10`, so it is immediate.
-/

open OMA.S_oeis_a330996

namespace OMA.R_oeis_a330996_R1

/-- The finitely many cases `6 ≤ n ≤ 10`, each a rational comparison. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 10 → (p n : ℚ) / q n ≤ (p (n + 1) : ℚ) / q (n + 1)

/-- The remaining tail `10 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 < n → (p n : ℚ) / q n ≤ (p (n + 1) : ℚ) / q (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330996.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 10
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a330996_R1
