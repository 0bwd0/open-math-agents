import Mathlib
/-! # Shifts-induced group of a toroidal cube
https://mathoverflow.net/questions/332441

For side length at least three, the last proposed quotient fails the conjugation test for normality.
-/
namespace OMA.S_mo_332441
abbrev Cube (d n : ℕ) := Fin d → ZMod n

def G (d n k : ℕ) : Subgroup (Equiv.Perm (Cube d n)) :=
  Subgroup.closure {p | ∃ (S : Finset (Fin d)) (i : Fin d) (y : Cube d n),
    S.card = k ∧ i ∈ S ∧ ∀ x j, p x j =
      if j = i ∧ (∀ l ∉ S, x l = y l) then x j + 1 else x j}

theorem main : ∀ d n : ℕ, 2 ≤ d → 3 ≤ n → ∃ g ∈ G d n (d-1),
    ∃ t ∈ G d n d, g * t * g⁻¹ ∉ G d n d := by sorry
end OMA.S_mo_332441
