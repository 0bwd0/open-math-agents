import Mathlib

/-! # Convergence rate for product of stochastic matrices
https://mathoverflow.net/questions/119025

Index the initial condition by zero. Measure consensus error by pairwise differences,
with initial diameter at most one. The rate is an iteration bound at tolerance ε;
s is the attained minimum of the subdominant spectral radii. -/
namespace OMA.S_mo_119025
open Polynomial

theorem main : ∀ n : ℕ, 0 < n → ∃ N : ℝ → ℝ → ℕ,
  ∀ (A : ℕ → Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (z : ℕ → Fin n → ℂ) (s : ℝ) (x : ℕ → Fin (n+1) → ℝ),
    (∀ t i j, 0 ≤ A t i j) → (∀ t i, ∑ j, A t i j = 1) →
    (∀ t, ∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < (A t ^ k) i j) →
    (∀ t, ((A t).map (algebraMap ℝ ℂ)).charpoly =
      (X - 1) * ∏ i, (X - C (z t i))) →
    (∀ t i, ‖z t i‖ < 1) →
    (∃ r : ℕ → ℝ, (∀ t, IsGreatest (Set.range (fun i => ‖z t i‖)) (r t)) ∧
      IsLeast (Set.range r) s) →
    (∀ i j, |x 0 i - x 0 j| ≤ 1) →
    (∀ t, x (t+1) = (A t).mulVec (x t)) →
    ∀ ε : ℝ, 0 < ε → ∀ t ≥ N s ε, ∀ i j, |x t i - x t j| ≤ ε := by sorry
end OMA.S_mo_119025
