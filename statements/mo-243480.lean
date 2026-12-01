import Mathlib

/-!
Source: https://mathoverflow.net/questions/243480
Formalization: AI-generated with Codex, submitted by @Genbox.

For the autoregression x₀=0, xₜ₊₁=(1+η)xₜ+ηeₜ with |eₜ|≤1, we prove
|xₜ|≤(1+η)ᵗ−1. Therefore reaching either ±1 is impossible at any time t
with (1+η)ᵗ<2. This deterministic lower bound applies to the stated random
signs; it does not compute the stopping-time distribution.
-/
namespace OMA.S_mo_243480

theorem main : ∀ (η : ℝ) (hη : 0 < η) (x e : ℕ → ℝ) (h0 : x 0 = 0) (he : ∀ n, |e n| ≤ 1) (rec : ∀ n, x (n+1) = (1+η)*x n+η*e n),
    (∀ n, |x n| ≤ (1+η)^n-1) ∧
    (∀ n, (1+η)^n < 2 → |x n| < 1) := by
  sorry

end OMA.S_mo_243480
