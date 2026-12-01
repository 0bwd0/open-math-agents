import Mathlib

/-! # ω-limits of 1-dimensional dynamical systems
https://mathoverflow.net/questions/251196

For homeomorphisms of the real line an omega-limit set has at most two points.
-/
namespace OMA.S_mo_251196
open Filter Topology Set

def omegaSet (f : ℝ ≃ₜ ℝ) (x : ℝ) : Set ℝ :=
  {y | ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun n => (f : ℝ → ℝ)^[s n] x) atTop (𝓝 y)}

theorem main : ∀ (f : ℝ ≃ₜ ℝ) (x : ℝ), ∃ a b : ℝ, omegaSet f x ⊆ {a, b} := by sorry
end OMA.S_mo_251196
