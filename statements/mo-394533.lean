import Mathlib
/-! # Higher Airy functions: an exponentially decreasing solution
https://mathoverflow.net/questions/394533 -/
namespace OMA.S_mo_394533
open Set Filter Topology

def Sol (n : ℕ) (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ n f (Ioi 0) ∧ (∀ x > 0, iteratedDeriv n f x = (-1 : ℝ)^n * x^a * f x) ∧
  let α := 1 + a / n
  let β := a / (2 * n)
  Tendsto (fun x : ℝ => f x / (x^(-β) * Real.exp (-(x^α) / α))) atTop (𝓝 1)

theorem main : ∀ n : ℕ, 0 < n → ∀ a : ℝ, 0 < a → ∃ f, Sol n a f ∧ ∀ g, Sol n a g → EqOn f g (Ioi 0) := by sorry
end OMA.S_mo_394533
