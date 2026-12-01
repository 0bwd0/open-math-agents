import Mathlib
/-! # Multiple Fourier series
https://mathoverflow.net/questions/414524 -/
namespace OMA.S_mo_414524
open Filter Topology
noncomputable def radius {n : ℕ} (m : Fin n → ℤ) : ℝ := Real.sqrt (∑ j, (m j : ℝ)^2)
noncomputable def ball (n : ℕ) (R : ℝ) : Finset (Fin n → ℤ) :=
  (Finset.Icc (fun _ => -⌊R⌋) (fun _ => ⌊R⌋)).filter (fun m => m ≠ 0 ∧ radius m ≤ R)
noncomputable def sphSum {n : ℕ} (x : Fin n → ℝ) (a R : ℝ) : ℂ :=
  ∑ m ∈ ball n R, Complex.exp ((2 * Real.pi * ∑ j, (m j : ℝ) * x j : ℝ) * Complex.I) / ((radius m ^ a : ℝ) : ℂ)
theorem main : ∀ (n : ℕ), 1 < n → ∀ (x : Fin n → ℝ) (a : ℝ), 0 < a →
  (((n : ℝ) / 2 - 1 / 2 < a → ∃ z : ℂ, Tendsto (sphSum x a) atTop (𝓝 z)) ∧
   (a < (n : ℝ) / 2 - 1 / 2 → Tendsto (fun R => ‖sphSum x a R‖) atTop atTop)) := by sorry
end OMA.S_mo_414524
