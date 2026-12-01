import Mathlib

/-! # Symmetry about the normal line of a plane curve
https://mathoverflow.net/questions/375073

We identify the oriented Euclidean plane with ℂ. The Frenet equation uses
multiplication by `I` for the positive quarter turn. With unit tangent `u`,
reflection in the normal through `p` is `z ↦ p - u² * conj (z-p)`.
-/
namespace OMA.S_mo_375073

theorem main : ∀ (a : ℝ), 0 < a → ∀ (α T : ℝ → ℂ) (k : ℝ → ℝ),
    (∀ s ∈ Set.Ioo (-a) a, HasDerivAt α (T s) s) →
    (∀ s ∈ Set.Ioo (-a) a, ‖T s‖ = 1) →
    (∀ s ∈ Set.Ioo (-a) a, HasDerivAt T ((k s : ℂ) * Complex.I * T s) s) →
    (∀ s ∈ Set.Ioo (-a) a, k s = k (-s)) →
    ∀ s ∈ Set.Ioo (-a) a, α (-s) = α 0 - T 0 ^ 2 * (starRingEnd ℂ) (α s - α 0) := by sorry

end OMA.S_mo_375073
