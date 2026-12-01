import Mathlib
/-! # Hitting time of a specific Markov chain using martingale approach (or otherwise)
https://mathoverflow.net/questions/259331 -/
namespace OMA.S_mo_259331
noncomputable section
def up (n : ℕ) (c : ℝ) (k : ℕ) := (1 - (k : ℝ) / n) * (1-c)
def down (n : ℕ) (c : ℝ) (k : ℕ) := c * (k : ℝ) / n
/-- One step with killing at zero, acting on payoffs. -/
def step (n : ℕ) (c : ℝ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else up n c k * f (min (k+1) n) + down n c k * f (k-1) + (1-up n c k-down n c k) * f k
/-- P_k(τ₀ > t), by conditioning on the first step. -/
def tail (n : ℕ) (c : ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 0 else 1
  | t+1, k => step n c (tail n c t) k
def potential (r : ℝ) (k : ℕ) := 1-r^k
theorem main : ∀ (n : ℕ) (c : ℝ), 1 ≤ n → 0 < c → c ≤ 1 - 1/(n : ℝ) →
  let r := c / (2*n)
  let a := 1-(1-r)*r^(n+1)
  0 < a ∧ a < 1 ∧ ∀ k ≤ n, step n c (potential r) k ≤ a * potential r k ∧
    ∀ t, tail n c t k ≤ a^t * potential r k / (1-r) := by sorry
end
end OMA.S_mo_259331
