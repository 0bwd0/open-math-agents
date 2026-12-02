import OMAStatements.S_oeis_a377285
import Mathlib

/-!
# Reduction R1 for OEIS A377285

The conjecture (Chai Wah Wu) is that for `n > 12` no `n`-th forward difference of the strict
partition numbers `q = A000009` vanishes.

Direct proof is out of reach: it is a genuine open conjecture about the fine behaviour of the
higher finite differences of `q`.  Numerically (checked up to `k = 400`) no zero occurs for
`13 ≤ n ≤ 40`.

We reduce the statement to

* `H1`: the base case `n = 13` (no zero anywhere), and
* `H2`: zero-freeness of the `n`-th differences implies zero-freeness of the `(n+1)`-st
  differences, for every `n ≥ 13`.

The reduction is then a plain induction on `n` starting at `13`, since `12 < n ↔ 13 ≤ n`.
-/

open OMA.S_oeis_a377285

namespace OMA.R_oeis_a377285_R1

/-- Base case of the induction: the 13th forward differences of `q` never vanish. -/
def H1 : Prop :=
  ∀ k : ℕ, (Δ^[13] (fun m : ℕ => (q m : ℤ))) k ≠ 0

/-- Induction step: zero-freeness propagates one order up in the difference operator. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 ≤ n →
    (∀ k : ℕ, (Δ^[n] (fun m : ℕ => (q m : ℤ))) k ≠ 0) →
    ∀ k : ℕ, (Δ^[n + 1] (fun m : ℕ => (q m : ℤ))) k ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377285.main := by
  intro h1 h2 n hn k
  exact Nat.le_induction h1 (fun n hle ih => h2 n hle ih) n (by omega) k

end OMA.R_oeis_a377285_R1
