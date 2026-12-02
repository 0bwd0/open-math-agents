import OMAStatements.S_oeis_a347261
import Mathlib

/-!
# Reduction for A347261: Tiffin's conjecture `a(n) = 33 * A341623(n)`

The claim `Nat.nth IsA n = 33 * Nat.nth IsB n` for every `n` is Tiffin's open
conjecture (OEIS A347261).  This reduction splits it into a finite computational
part and a general part.

The general part `H2` is the actual open content: it is exactly Tiffin's
conjecture for all indices past the listed initial segment.  The bounded part
`H1` only asks for the first few terms of both sequences, which are explicitly
listed in the OEIS entries (924, 2970, 16368, 18018, 268224, 1107161088, ...
and 28, 90, 496, 546, 8128, 33550336, ...): the map `k ↦ 33*k` sends the
second list to the first.

Proving `H1` is a finite verification.  Note that `IsA` and `IsB` carry no
`Decidable` instance (`ArithmeticFunction.sigma` is noncomputable), so the
evaluation has to be done on the underlying equations
`11 * sigma 1 k = 32 * k` and `sigma 1 (3 * k) = 8 * k`, which do reduce in the
kernel (e.g. `sigma 1 924 = 2688` by `decide` with a raised `maxRecDepth`),
combined with `Nat.nth_zero_of_exists` / `Nat.find_eq_iff` and
`Nat.nth_of_forall_not` for the indices beyond the last known term.
-/

open OMA.S_oeis_a347261

namespace OMA.R_oeis_a347261_R1

/-- Casos acotados verificables computacionalmente: `n < 25`. -/
def H1 : Prop := ∀ n : ℕ, n < 25 → Nat.nth IsA n = 33 * Nat.nth IsB n

/-- Caso general restante: `25 ≤ n`. -/
def H2 : Prop := ∀ n : ℕ, 25 ≤ n → Nat.nth IsA n = 33 * Nat.nth IsB n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347261.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 25 with h | h
  · exact h1 n h
  · exact h2 n h

end OMA.R_oeis_a347261_R1
