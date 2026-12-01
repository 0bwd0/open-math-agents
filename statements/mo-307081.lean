import Mathlib
/-! # Power series and roots of unity
https://mathoverflow.net/questions/307081

With principal complex powers, expansion of each exponential gives the following Taylor coefficient. We bound the leading degree in terms of the common cardinality.
-/
namespace OMA.S_mo_307081
noncomputable def coeff (X Y : Finset ℂ) (j : ℕ) : ℂ :=
  ((∑ x ∈ X, Complex.log x ^ j) - ∑ y ∈ Y, Complex.log y ^ j) / j.factorial

theorem main : ∀ (p n : ℕ), p.Prime → Odd p → ∀ X Y : Finset ℂ,
    (∀ x ∈ X, x ^ p = 1) → (∀ y ∈ Y, y ^ p = 1) →
    X.card = n → Y.card = n → X ≠ Y →
    ∃ k : ℕ, 0 < k ∧ k < 2 * n ∧ coeff X Y k ≠ 0 ∧ ∀ j < k, coeff X Y j = 0 := by sorry
end OMA.S_mo_307081
