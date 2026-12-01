import Mathlib
/-! # Hitting time of the ball for a simple random walk in a Cayley graph
https://mathoverflow.net/questions/496063 -/
namespace OMA.S_mo_496063
open scoped BigOperators ENNReal
/-- Word length for the given finite symmetric generating set, with its metric laws. -/
structure Cayley (G : Type*) [Group G] where
  S : Finset G
  nonempty : S.Nonempty
  loopless : 1 ∉ S
  symm : ∀ s ∈ S, s⁻¹ ∈ S
  len : G → ℕ
  words : ∀ x n, len x ≤ n ↔ ∃ w : List G, w.prod = x ∧ w.length ≤ n ∧ ∀ s ∈ w, s ∈ S
  inv_len : ∀ x, len x⁻¹ = len x
  subadd : ∀ x y, len (x*y) ≤ len x + len y
variable {G : Type*} [Group G]
noncomputable def avg (C : Cayley G) (f : G → ℝ) (x : G) : ℝ :=
  (∑ s ∈ C.S, f (x*s)) / C.S.card
/-- Expected distance after n steps, starting at x. -/
noncomputable def displacement (C : Cayley G) : ℕ → G → ℝ
  | 0, x => C.len x
  | n+1, x => avg C (displacement C n) x
/-- Expected hitting time truncated at t, from inside the closed k-ball. -/
noncomputable def truncated (C : Cayley G) (k : ℕ) : ℕ → G → ℝ
  | 0, _ => 0
  | t+1, x => if C.len x < k then 1 + avg C (truncated C k t) x else 0
/-- Monotone truncation definition of the expected hitting time from the identity. -/
noncomputable def tau (C : Cayley G) (k : ℕ) : ℝ≥0∞ :=
  ⨆ t, ENNReal.ofReal (truncated C k t 1)
/-- If the drift at time n exceeds 2k, it bounds the mean time to hit sphere k.
In particular taking n at the scale where the drift reaches 3k gives tau ≤ n. -/
theorem main : ∀ {G : Type*} [Group G] [Infinite G] (C : Cayley G) (k n : ℕ),
    0 < k → 2 * (k : ℝ) < displacement C n 1 →
    tau C k ≤ ENNReal.ofReal ((n : ℝ) * k / (displacement C n 1 - 2*k)) := by sorry
end OMA.S_mo_496063
