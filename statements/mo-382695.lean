import Mathlib
/-! # Existence of infinite horizon values in dynamic programming
https://mathoverflow.net/questions/382695

For a policy's time-indexed rewards and stochastic kernels, assume a uniform
reward bound. The discounted backward evaluations converge from every fixed
terminal vector to the same value at each starting time.
-/
namespace OMA.S_mo_382695
open Filter Topology
noncomputable def horizon {s : ℕ} (a : ℝ) (r : ℕ → Fin s → ℝ)
    (P : ℕ → Fin s → Fin s → ℝ) (v : Fin s → ℝ) : ℕ → ℕ → Fin s → ℝ
  | 0, _, i => v i
  | n+1, t, i => r t i + a * ∑ j, P t i j * horizon a r P v n (t+1) j

theorem main : ∀ (s : ℕ), 0 < s → ∀ (a : ℝ), 0 ≤ a → a < 1 →
    ∀ (r : ℕ → Fin s → ℝ) (P : ℕ → Fin s → Fin s → ℝ),
    (∃ B : ℝ, ∀ t i, |r t i| ≤ B) → (∀ t i j, 0 ≤ P t i j) →
    (∀ t i, ∑ j, P t i j = 1) → ∃ V : ℕ → Fin s → ℝ,
    (∀ t (v : Fin s → ℝ), Tendsto (fun n => horizon a r P v n t) atTop (𝓝 (V t))) ∧
    ∀ t i, V t i = r t i + a * ∑ j, P t i j * V (t+1) j := by sorry
end OMA.S_mo_382695
