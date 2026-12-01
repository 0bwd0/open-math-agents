import Mathlib

/-! # Matroid Representation of the Antichains of a Poset
https://mathoverflow.net/questions/242752

A signed enumeration criterion using only intersection sizes of the selected antichains.
-/
namespace OMA.S_mo_242752

theorem main : ∀ (P I : Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    [Fintype I] [DecidableEq I] (A : I → Finset P),
    (∀ i, IsAntichain (· ≤ ·) (A i : Set P)) →
    (LinearIndependent ℝ (fun i p => if p ∈ A i then (1 : ℝ) else 0) ↔
      (∑ σ : Equiv.Perm I, Equiv.Perm.sign σ •
        ∏ i, (((A (σ i) ∩ A i).card : ℕ) : ℤ)) ≠ 0) := by sorry

end OMA.S_mo_242752
