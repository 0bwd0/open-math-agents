import Mathlib

/-!
# How many cap sets are there?
[Source](https://mathoverflow.net/questions/469167)
-/

namespace OMA.S_mo_469167

/-- A subset of `𝔽₃ⁿ` is a cap set if it contains no three distinct elements summing to zero
(equivalently, no affine line). -/
def IsCapSet (n : ℕ) (S : Finset (Fin n → ZMod 3)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y + z = 0 → x = y ∧ y = z

/-- The maximum cardinality of a cap set in `𝔽₃ⁿ`. -/
noncomputable def maxCapSetCard (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (IsCapSet n)).sup Finset.card

/-- The number of maximum-cardinality cap sets in `𝔽₃ⁿ`. -/
noncomputable def numMaxCapSets (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun S : Finset (Fin n → ZMod 3) =>
    IsCapSet n S ∧ S.card = maxCapSetCard n)).card

theorem main :
    (∀ n : ℕ, 3 ^ n ∣ numMaxCapSets n ∧ 3 ^ n ≤ numMaxCapSets n) ∧
    (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, C ^ n ≤ (numMaxCapSets n : ℝ)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, (numMaxCapSets n : ℝ) ≤ (1 + δ) ^ (3 ^ n)) := by
  sorry

end OMA.S_mo_469167
