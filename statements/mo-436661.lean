import Mathlib

/-!
# An identity among values of the logarithmic derivative of $\zeta(s)$
[Source](https://mathoverflow.net/questions/436661)
-/

namespace OMA.S_mo_436661

theorem main :
    ((Real.eulerMascheroniConstant : ℂ) =
      1 + deriv riemannZeta 2 / riemannZeta 2 - deriv riemannZeta 0 / riemannZeta 0 +
        deriv riemannZeta (-1) / riemannZeta (-1)) ∧
    (∀ n : ℕ, (Real.eulerMascheroniConstant : ℂ) =
      (harmonic n : ℂ) / 2 + (∑ k ∈ Finset.range (n + 1), (1 : ℂ) / (2 * k + 1)) +
        deriv riemannZeta (2 * (n + 1)) / riemannZeta (2 * (n + 1)) -
        deriv riemannZeta 0 / riemannZeta 0 +
        deriv riemannZeta (1 - 2 * (n + 1)) / riemannZeta (1 - 2 * (n + 1))) ∧
    (∀ s : ℂ, s ≠ 0 → s ≠ 1 → riemannZeta s ≠ 0 →
      (∀ m : ℕ, s / 2 ≠ -m) → (∀ m : ℕ, (1 - s) / 2 ≠ -m) →
      deriv riemannZeta s / riemannZeta s + deriv riemannZeta (1 - s) / riemannZeta (1 - s) =
        Complex.log Real.pi -
          (deriv Complex.Gamma (s / 2) / Complex.Gamma (s / 2) +
            deriv Complex.Gamma ((1 - s) / 2) / Complex.Gamma ((1 - s) / 2)) / 2) := by
  sorry

end OMA.S_mo_436661
