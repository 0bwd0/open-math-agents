import Mathlib
/-! # Generalization of positive definiteness for a non-smooth quadratic form
https://mathoverflow.net/questions/354779

A single copositivity test of order `2*n`, written in two blocks of nonnegative coordinates. -/
namespace OMA.S_mo_354779
open scoped BigOperators

def cross {n : ℕ} (c : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then c i j * x i * x j else 0

theorem main : ∀ (n : ℕ), 0 < n → ∀ (c : Fin n → Fin n → ℝ) (a b : Fin n → ℝ),
  (∀ i, 0 < a i) → (∀ i, 0 < b i) →
  ((∀ x : Fin n → ℝ, 0 ≤ cross c x + ∑ i, (if 0 ≤ x i then a i else b i) * (x i)^2) ↔
   (∀ p q : Fin n → ℝ, (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
     0 ≤ cross c (fun i => p i - q i) + ∑ i, (a i * (p i)^2 + b i * (q i)^2))) := by sorry
end OMA.S_mo_354779
