import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Ring.Int.Parity

/-! OEIS A226617 (Geoffrey H. Morley). For each positive n there is an odd
positive parameter k for which a primitive positive cycle through 1 has
exactly n odd members. Any cycle containing 1 is primitive, since no common
integer factor greater than one divides its elements.

The sequence is positive exactly when such a parameter exists.
Source: https://oeis.org/A226617
Formalization: @cphysics2001
-/
namespace OMA.S_oeis_a226617

def step (k x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + k) / 2

/-- First return to 1 ensures a single circuit is counted. -/
def HasCycle (k : ℤ) (n : ℕ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ (step k)^[L] 1 = 1 ∧
    (∀ i < L, 0 < (step k)^[i] 1) ∧
    (∀ i, 0 < i → i < L → (step k)^[i] 1 ≠ 1) ∧
    ((Finset.range L).filter (fun i => (step k)^[i] 1 % 2 = 1)).card = n

theorem main :
    ∀ n : ℕ, 0 < n → ∃ k : ℤ, 0 < k ∧ Odd k ∧ HasCycle k n := by
  sorry

end OMA.S_oeis_a226617
