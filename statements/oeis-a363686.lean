import Mathlib.Data.Nat.ModEq

namespace OMA.S_oeis_a363686

/-- Heap-indexed tree of (representative, modulus) pairs. Index 1 is the
root, and children 2i and 2i+1 use factors 2 and 4, respectively. -/
def node (i : ℕ) : ℕ × ℕ :=
  if 1 < i then
    let (m, r) := node (i / 2)
    let e := 2 ^ (1 + i % 2)
    let j := ((List.range 3).find? fun j => (e * (m + j * r) - 1) % 3 == 0).getD 0
    ((e * (m + j * r) - 1) / 3, e * r)
  else (5, 8)
termination_by i
decreasing_by omega

/-- The conjecture in the Comments of OEIS A363686: the attached classes
cover every odd integer greater than 1 exactly once. The attached modulus
is the second component of the node, not the modulus in the Formula comment. -/
theorem main :
    ∀ n : ℕ, n % 2 = 1 → 1 < n →
      ∃! i : ℕ, 1 ≤ i ∧ n ≡ (node i).1 [MOD (node i).2] := by
  sorry

end OMA.S_oeis_a363686
