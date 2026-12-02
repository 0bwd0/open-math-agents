import Mathlib

/-!
# Truncation operators on `H^∞(𝔻)` and on `H^∞(𝔻²)`

Source: https://mathoverflow.net/questions/396080

Question: for `f(z) = ∑ aₙ zⁿ` in `H^∞(𝔻)`, the bounded holomorphic functions on the unit disk
`𝔻`, let `T_x f(z) = ∑_{n ≤ x} aₙ zⁿ`; it is known that `‖T_x‖ ≍ log x`. For
`f(z, w) = ∑ a_{n,m} zⁿ wᵐ` in `H^∞(𝔻²)`, `a, b ≥ 1` and `x > 0`, let
`T_{a,b,x} f(z, w) = ∑_{a n + b m ≤ x} a_{n,m} zⁿ wᵐ`. Do there exist `a, b ≥ 1` and `x > 0` such
that `‖T_{a,b,x}‖ > ‖T_x‖`? `main` states that there do, the answer the question expects. The
question notes that without `a, b ≥ 1` the answer is trivially yes, and that
`‖T_{a,b,x}‖ ≤ ‖T_x‖` whenever `a` and `b` are integers.

Conventions:
* `H^∞` carries the supremum norm over the open disk `𝔻` or the open bidisk `𝔻²`, and `‖T_x‖`,
  `‖T_{a,b,x}‖` are operator norms: suprema of `‖T f‖_∞` over `f` in the closed unit ball.
* A function in the closed unit ball of `H^∞(𝔻)` is described by its Taylor coefficients: a
  sequence `c : ℕ → ℂ` whose power series converges at every point of `𝔻`, with sum of modulus at
  most `1` there. Likewise for `H^∞(𝔻²)`, with `c : ℕ × ℕ → ℂ` and the double power series
  `∑ c_{n,m} zⁿ wᵐ`, summed unconditionally (as is automatic for power series inside their domain
  of convergence).
* The operator norms are suprema in `ℝ≥0∞`; they are finite, since the Taylor coefficients of a
  function in the unit ball have modulus at most `1`.
* For `a, b ≥ 1` every index with `a n + b m ≤ x` has `n, m ≤ ⌊x⌋`, so the sum defining
  `T_{a,b,x}` runs over the indices `n, m ≤ ⌊x⌋` with `a n + b m ≤ x`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_396080

open scoped ENNReal

/-- Taylor coefficients of the functions in the closed unit ball of `H^∞(𝔻)`. -/
def unitBallDisk : Set (ℕ → ℂ) :=
  {c | ∀ z : ℂ, ‖z‖ < 1 → Summable (fun n : ℕ => c n * z ^ n) ∧ ‖∑' n : ℕ, c n * z ^ n‖ ≤ 1}

/-- Taylor coefficients of the functions in the closed unit ball of `H^∞(𝔻²)`. -/
def unitBallBidisk : Set (ℕ × ℕ → ℂ) :=
  {c | ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 →
    Summable (fun p : ℕ × ℕ => c p * z ^ p.1 * w ^ p.2) ∧
      ‖∑' p : ℕ × ℕ, c p * z ^ p.1 * w ^ p.2‖ ≤ 1}

/-- The operator norm `‖T_x‖` on `H^∞(𝔻)`, where `T_x` keeps the terms `aₙ zⁿ` with `n ≤ x`. -/
noncomputable def truncNormDisk (x : ℝ) : ℝ≥0∞ :=
  ⨆ c ∈ unitBallDisk, ⨆ z : ℂ, ⨆ _ : ‖z‖ < 1,
    (‖∑ n ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun n : ℕ => (n : ℝ) ≤ x), c n * z ^ n‖₊ : ℝ≥0∞)

/-- The operator norm `‖T_{a,b,x}‖` on `H^∞(𝔻²)`, where `T_{a,b,x}` keeps the terms
`a_{n,m} zⁿ wᵐ` with `a n + b m ≤ x` (and `n, m ≤ ⌊x⌋`, which follows when `a, b ≥ 1`). -/
noncomputable def truncNormBidisk (a b x : ℝ) : ℝ≥0∞ :=
  ⨆ c ∈ unitBallBidisk, ⨆ z : ℂ, ⨆ w : ℂ, ⨆ _ : ‖z‖ < 1 ∧ ‖w‖ < 1,
    (‖∑ p ∈ (Finset.range (⌊x⌋₊ + 1) ×ˢ Finset.range (⌊x⌋₊ + 1)).filter
        (fun p : ℕ × ℕ => a * p.1 + b * p.2 ≤ x), c p * z ^ p.1 * w ^ p.2‖₊ : ℝ≥0∞)

theorem main :
    ∃ a b x : ℝ, 1 ≤ a ∧ 1 ≤ b ∧ 0 < x ∧ truncNormDisk x < truncNormBidisk a b x := by
  sorry

end OMA.S_mo_396080
