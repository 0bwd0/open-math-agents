import Mathlib
/-! # Extension of the Gershgorin circle theorem for symmetric matrices and localization of positive eigenvalues
https://mathoverflow.net/questions/411905
-/
namespace OMA.S_mo_411905
open scoped BigOperators
/-- Strict diagonal dominance with positive diagonal after a positive diagonal similarity suffices, even when the unscaled discs cross zero. -/
theorem main : ∀ (n : ℕ) (_ : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
    (∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ ∀ i,
      (∑ j ∈ Finset.univ.erase i, |A i j| * w j) < A i i * w i) →
    ∀ k, 0 < hA.eigenvalues k ∧ ∃ i, |hA.eigenvalues k - A i i| ≤
      ∑ j ∈ Finset.univ.erase i, |A i j| := by sorry
end OMA.S_mo_411905
