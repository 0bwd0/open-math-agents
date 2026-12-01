import Mathlib

/-! # An ordinary generating function for non-crossing substitution
https://mathoverflow.net/questions/210266

We use the given Kreweras enumeration for the cardinalities of the substitution.
Weak compositions can be used in its inner sum since the inner species has size zero in arity zero.
The answer is a locally finite differential expansion, stated coefficientwise.
-/
namespace OMA.S_mo_210266
open PowerSeries
noncomputable def ogf (a : ℕ → ℕ) : PowerSeries ℚ := mk fun n => (a n : ℚ)

noncomputable def ncOGF (f g : ℕ → ℕ) : PowerSeries ℚ := mk fun n =>
  (if n = 0 then (f 0 : ℚ) else 0) + ∑ j ∈ Finset.range n,
    ((f (j+1) : ℚ) * n.choose j / (j+1)) *
      ∑ l ∈ (Finset.range (j+1)).finsuppAntidiag n, ∏ i ∈ Finset.range (j+1), (g (l i) : ℚ)

theorem main : ∀ (f g : ℕ → ℕ), g 0 = 0 → ∀ n : ℕ,
    coeff n (ncOGF f g) = coeff n (C (f 0 : ℚ) + ∑ j ∈ Finset.range n,
      C ((f (j+1) : ℚ) / (j+1).factorial) *
        (X ^ j * ((derivative ℚ)^[j]) ((ogf g) ^ (j+1)))) := by sorry
end OMA.S_mo_210266
