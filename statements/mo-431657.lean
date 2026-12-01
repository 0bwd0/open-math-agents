import Mathlib

namespace OMA.S_mo_431657

/-- https://mathoverflow.net/questions/431657
When both matrix dimensions are one and the coefficients are not all
zero, the problem has the closed-form solution y=1 and
x=(∑ aᵢbᵢ)/(∑ aᵢ²). It works for any sample size. -/
theorem main : ∀ (n : ℕ) (a b : Fin n → ℝ) (ha : 0 < ∑ i, (a i)^2),
    ∀ x y : ℝ,
      (∑ i, (b i - a i * ((∑ j, a j * b j) / (∑ j, (a j)^2)))^2) ≤
      ∑ i, (b i - a i * (x*y))^2 := by
  sorry

end OMA.S_mo_431657
