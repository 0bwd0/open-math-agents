import Mathlib
/-! # Number of Dyck paths up to stable equivalence
https://mathoverflow.net/questions/333523
-/
namespace OMA.S_mo_333523
/-- First-return encoding: a nonempty path is U p D q. -/
def Path : ℕ → Type
  | 0 => PUnit
  | n+1 => (i : Fin (n+1)) × Path i.val × Path (n-i.val)
termination_by n => n
/-- Multiplicities of the positive component lengths, with total semilength n. -/
abbrev Profile (n : ℕ) := {m : Fin n → Fin (n+1) // ∑ i, (i.val+1)*(m i).val = n}
/-- A graded multiset of irreducibles. A component of length i+1 is U p D
with p of length i. Sym forgets the order of these components. -/
abbrev Classes (n : ℕ) := (m : Profile n) × ((i : Fin n) → Sym (Path i.val) (m.val i).val)
theorem main : ∀ n, Nat.card (Classes n) = ∑ m : Profile n, ∏ i : Fin n,
    (catalan i.val + (m.val i).val - 1).choose (m.val i).val := by sorry
end OMA.S_mo_333523
