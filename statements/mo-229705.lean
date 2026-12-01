import Mathlib
/-! # Density of ratios of an arbitrary increasing sequence of prime numbers
https://mathoverflow.net/questions/229705

A sufficient relative-gap condition: the ratios of successive terms tend to one.
Density is expressed by meeting every open interval with positive endpoints. -/
namespace OMA.S_mo_229705
open Filter Topology
theorem main : ∀ (p : ℕ → ℕ), StrictMono p → (∀ n, (p n).Prime) →
    Tendsto (fun n => (p (n+1) : ℝ) / p n) atTop (𝓝 1) →
    ∀ a b : ℝ, 0 < a → a < b → ∃ n m : ℕ, a < (p n : ℝ) / p m ∧ (p n : ℝ) / p m < b := by sorry
end OMA.S_mo_229705
