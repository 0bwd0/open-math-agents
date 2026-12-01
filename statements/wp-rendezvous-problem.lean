import Mathlib

/-!
# Optimal finite-horizon symmetric rendezvous on two locations

Source: https://en.wikipedia.org/wiki/Rendezvous_problem
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

Two players start at different sites and may stay or switch at each
round. Meetings are counted at round boundaries. We verify that
failure to meet is equivalent to choosing identical move schedules.
For independent draws from a shared distribution, the smallest
failure probability is 2 to the power minus n, attained by uniform
random schedules.
-/

namespace OMA.S_wp_rendezvous_problem

abbrev Plan (n : ℕ) := Fin n → Bool

def flipAt {n : ℕ} (p : Plan n) (t : ℕ) : Bool :=
  if h : t < n then p ⟨t,h⟩ else false

def location {n : ℕ} (p : Plan n) (start : Bool) : ℕ → Bool
  | 0 => start
  | t+1 => xor (location p start t) (flipAt p t)

theorem main : ∀ (n : ℕ),
    (∀ p q : Plan n, (∀ t ≤ n, location p false t ≠ location q true t) ↔ p = q) ∧
    (∀ p : Plan n → ℝ, (∑ s, p s) = 1 →
      1 / (2 : ℝ)^n ≤ ∑ s, (p s)^2) ∧
    (∃ p : Plan n → ℝ, (∀ s, 0 ≤ p s) ∧ (∑ s, p s) = 1 ∧
      (∑ s, (p s)^2) = 1 / (2 : ℝ)^n) := by
  sorry

end OMA.S_wp_rendezvous_problem
