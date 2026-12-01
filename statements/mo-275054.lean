import Mathlib

/-!
# Element orders in a cyclic group

For n ≥ 2, the additive cyclic group ℤ/nℤ has elements of orders 1 and n,
and every element order divides n. This gives an explicit family of groups
for the lower-bound question and exhibits at least two distinct orders; it
does not claim an asymptotically sharp density.

Source: https://mathoverflow.net/questions/275054
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_275054

theorem main : ∀ n : ℕ, 2 ≤ n →
    addOrderOf (0 : ZMod n) = 1 ∧ addOrderOf (1 : ZMod n) = n ∧
    (∀ x : ZMod n, addOrderOf x ∣ n) := by sorry

end OMA.S_mo_275054