import Mathlib.GroupTheory.Perm.Finite
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# A bound on the number of subgroups of the symmetric group

Source: https://mathoverflow.net/questions/454661/subgroups-of-the-symmetric-group-and-binary-relations

This states the suggested negative answer to the counting question, not the
separate motivation about which subgroups preserve a binary relation.
-/
namespace OMA.S_mo_454661

/-- For fewer than 94 letters, the number of subgroups of the full symmetric
group is at most the number of binary relations on the letters. -/
theorem main :
∀ (n : ℕ) (_hn : n < 94),
    Nat.card (Subgroup (Equiv.Perm (Fin n))) ≤ 2 ^ (n * n) := by
  sorry

end OMA.S_mo_454661
