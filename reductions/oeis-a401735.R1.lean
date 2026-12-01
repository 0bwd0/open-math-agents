import OMAStatements.S_oeis_a401735
import Mathlib

/-!
# A401735: bounded base range plus the remaining general range

The greedy square-free array is uniquely determined by the mex recurrence, so the
conjecture `T x y <= max {T k k : k < x}` for `y < x` can be attacked by
splitting on the size of `x`.

* `H1` is the bounded part `x <= 25`. The array is pinned down by the recurrence
  (each entry depends only on entries with smaller coordinate sum), so `H1` is a
  finite computation over the `26 x 26` initial block; the accompanying step
  file evaluates it.
* `H2` is the remaining general part `25 < x`, where no bounded evaluation is
  available and the full inductive structure of the array is needed.

Neither hypothesis is known in the literature for this recently submitted
array; `main` shows that together they give the stated conjecture.
-/

namespace OMA.R_oeis_a401735_R1

open OMA.S_oeis_a401735

/-- Bounded range: the conjecture on the initial block `x <= 25`. -/
def H1 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, IsT T → ∀ x y : ℕ, x ≤ 25 → y < x →
    T x y ≤ (Finset.range x).sup (fun k => T k k)

/-- General range: the conjecture beyond the evaluated block. -/
def H2 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, IsT T → ∀ x y : ℕ, 25 < x → y < x →
    T x y ≤ (Finset.range x).sup (fun k => T k k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401735.main := by
  intro hbounded hgeneral T hT x y hxy
  by_cases hx : x ≤ 25
  · exact hbounded T hT x y hx hxy
  · exact hgeneral T hT x y (Nat.lt_of_not_le hx) hxy

end OMA.R_oeis_a401735_R1
