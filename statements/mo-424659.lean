import Mathlib
/-! # How can I show that the exponents are not blowing up?
https://mathoverflow.net/questions/424659 -/
namespace OMA.S_mo_424659
open Filter Topology

theorem main : ∀ (N : ℕ), 2 < N → ∀ (γ p q : ℝ),
  let s : ℝ := 2 * N / (N - 2 : ℝ)
  let a := s / 2
  let b := a * (q - 2) / (a - 1)
  1 < γ → γ + 2 < s → γ + 2 < p → p < a * (γ + 2) →
  γ + 2 < q → q < min p s → ∀ r : ℕ → ℝ, r 0 = s →
  (∀ k, r (k+1) = a * (r k + 2 - q)) →
  (∀ k : ℕ, (∑ i ∈ Finset.range k, a ^ (i+1)) = a * (a^k - 1) / (a - 1)) ∧
  Tendsto r atTop atTop ∧
  Tendsto (fun k => (∑ i ∈ Finset.range k, a ^ (i+1)) / r k) atTop (𝓝 ((a / (a - 1)) / (s - b))) ∧
  Tendsto (fun k => a^k * r 0 / r k) atTop (𝓝 (s / (s - b))) := by sorry
end OMA.S_mo_424659
