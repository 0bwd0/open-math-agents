import Mathlib

/-! # A variant of the capset problem
https://mathoverflow.net/questions/362228

The exponent in the proposed uniform bound is p, as in the displayed question.
-/
namespace OMA.S_mo_362228

abbrev V (p n : ℕ) := Fin n → ZMod p

def OnlyDegenerate {p n : ℕ} (A : Finset (V p n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
    x + y = 2 • a → x + z = 2 • b → y + z = 2 • c →
      x = y ∨ x = z ∨ y = z

theorem main : ∀ p : ℕ, p.Prime → 2 < p → ∃ θ : ℝ, θ < p ∧
    ∀ n : ℕ, 0 < n → ∀ A : Finset (V p n), OnlyDegenerate A → (A.card : ℝ) ≤ θ ^ p := by sorry

end OMA.S_mo_362228
