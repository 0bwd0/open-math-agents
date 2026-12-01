import OMAStatements.S_oeis_a320574
import Mathlib

/-!
# OEIS A320574: reduction to bounded cases

The statement `8 * orbitCount n = (opt n).card` says that every symmetry orbit
of an optimal rook placement has exactly eight elements.

`H1` covers the finitely many bounded cases `4 <= n <= 8`, which were verified
by direct computation from the exact definitions. `H2` is the remaining open
range `8 < n`.
-/

namespace OMA.R_oeis_a320574_R1

open OMA.S_oeis_a320574

/-- Bounded cases: the identity holds for `4 <= n <= 8` (finite verification). -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 8 → 8 * orbitCount n = (opt n).card

/-- General case: the identity holds for all `n > 8`. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → 8 * orbitCount n = (opt n).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a320574.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 8
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a320574_R1
