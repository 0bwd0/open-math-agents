import OMAStatements.S_oeis_a336701
import Mathlib

open OMA.S_oeis_a336701

namespace OMA.R_oeis_a336701_R1

/-- Finite verification: every `1 <= k <= 25` satisfying the defining condition is odd. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → k ≤ 25 →
  oddPart (1 + oddPart (sigma k)) = oddPart (1 + k) → Odd k

/-- Remaining general case: every `k > 25` satisfying the condition is odd. -/
def H2 : Prop := ∀ k : ℕ, 25 < k →
  oddPart (1 + oddPart (sigma k)) = oddPart (1 + k) → Odd k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336701.main := by
  intro h1 h2 k hk h
  by_cases hle : k ≤ 25
  · exact h1 k hk hle h
  · exact h2 k (by omega) h

end OMA.R_oeis_a336701_R1
