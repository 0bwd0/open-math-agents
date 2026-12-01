import Mathlib

/-! # Alternate proof of uniqueness of integral curves to vector fields
https://mathoverflow.net/questions/361420 -/

namespace OMA.S_mo_361420
open Set
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main : ∀ (n : ℕ), 0 < n → ∀ (U : Set (E n)), IsOpen U → ∀ (V : E n → E n) (K : NNReal), LipschitzOnWith K V U → ∀ p ∈ U, ∀ ε : ℝ, 0 < ε → ∀ f g : ℝ → E n, f 0 = p → g 0 = p → (∀ t ∈ Ioo (-ε) ε, f t ∈ U ∧ HasDerivAt f (V (f t)) t) → (∀ t ∈ Ioo (-ε) ε, g t ∈ U ∧ HasDerivAt g (V (g t)) t) → EqOn f g (Ioo (-ε) ε) := by sorry
end OMA.S_mo_361420
