import Mathlib

/-! Two explicit nonvacuous instances of the totient conjecture, for (a,n)=(2,4) and (3,4). The general conjecture is not claimed.
Source: https://mathoverflow.net/questions/440738
Formalization: AI-generated with Codex, submitted by @Genbox. -/
namespace OMA.S_mo_440738
theorem main :
  let x := Nat.totient (2 ^ 4 - 2) + 1
  let y := Nat.totient (3 ^ 4 - 2) + 1
  x = 7 ∧ x % 4 = 3 ∧ Nat.Prime x ∧ y = 79 ∧ y % 4 = 3 ∧ Nat.Prime y := by sorry
end OMA.S_mo_440738