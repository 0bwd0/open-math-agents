import Mathlib

/-!
# A fixed-box bound for polynomial-value counts

For the two-variable quantity in the question, if B is fixed then the
number of pairs is bounded by (4B+1)², uniformly in X and in the polynomial
(or any integer-valued function). This isolates the dependence on B; it does
not assert an asymptotic when B varies with X.

Source: https://mathoverflow.net/questions/157673
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_157673

noncomputable def axis (B : ℕ) : Finset ℤ := Finset.Icc (-((2*B:ℕ):ℤ)) ((2*B:ℕ):ℤ)
noncomputable def points (B X : ℕ) (F : ℤ → ℤ → ℤ) : Finset (ℤ × ℤ) :=
  ((axis B).product (axis B)).filter (fun p =>
    B < max p.1.natAbs p.2.natAbs ∧ (F p.1 p.2).natAbs ≤ X)

theorem main : ∀ (B X : ℕ) (F : ℤ → ℤ → ℤ), (points B X F).card ≤ (4*B+1)^2 := by sorry

end OMA.S_mo_157673