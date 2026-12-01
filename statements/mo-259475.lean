import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Positive PID gains for a discrete equality-constrained quadratic

Source: https://mathoverflow.net/questions/259475/constrained-optimization-with-a-proportional-integral-derivative-pid-controlle

The objective is q/2 times the squared Euclidean distance from a given center,
with q positive. The constraint is one nonzero affine equality. The
proportional term sees the current residual, the integral term uses the sum
up to the preceding step, and the derivative term uses the forward change
in the residual, as specified in the question. The accumulated residual can
start at zero or at any other value.

The explicit positive gains give convergence from every initial state to
the unique constrained optimum and its Lagrange multiplier. This gives a
case in which the proposed discrete update works.
-/

namespace OMA.S_mo_259475

noncomputable section

open Filter
open scoped BigOperators Topology

def dot {V : Type*} [Fintype V] (a b : V → ℝ) : ℝ := ∑ i, a i * b i

structure State (V : Type*) where
  point : V → ℝ
  accumulated : ℝ
  multiplier : ℝ

def stepSize (q : ℝ) : ℝ := 1 / (2 * q)

def scale {V : Type*} [Fintype V] (q : ℝ) (a : V → ℝ) : ℝ :=
  stepSize q * dot a a

def proportional {V : Type*} [Fintype V] (q : ℝ) (a : V → ℝ) : ℝ :=
  (17 / 24) / scale q a

def integralGain {V : Type*} [Fintype V] (q : ℝ) (a : V → ℝ) : ℝ :=
  (1 / 4) / scale q a

def derivative {V : Type*} [Fintype V] (q : ℝ) (a : V → ℝ) : ℝ :=
  (5 / 12) / scale q a

def projectFactor {V : Type*} [Fintype V] (a z : V → ℝ) (b : ℝ) : ℝ :=
  (dot a z - b) / dot a a

def optimum {V : Type*} [Fintype V] (a z : V → ℝ) (b : ℝ) : V → ℝ :=
  fun j => z j - projectFactor a z b * a j

def optimalMultiplier {V : Type*} [Fintype V] (q : ℝ) (a z : V → ℝ) (b : ℝ) : ℝ :=
  q * projectFactor a z b

def iterateStep {V : Type*} [Fintype V] (q : ℝ) (a z : V → ℝ) (b : ℝ)
    (u : State V) : State V :=
  let y j := u.point j - stepSize q * (q * (u.point j - z j) + u.multiplier * a j)
  let e := dot a u.point - b
  ⟨y, u.accumulated + e, proportional q a * e + integralGain q a * u.accumulated +
    derivative q a * (dot a y - dot a u.point)⟩

def run {V : Type*} [Fintype V] (q : ℝ) (a z : V → ℝ) (b : ℝ) (u : State V) : ℕ → State V
  | 0 => u
  | n + 1 => iterateStep q a z b (run q a z b u n)

theorem main :
    ∀ (V : Type*) [Fintype V] (q : ℝ) (a z : V → ℝ) (b : ℝ),
      0 < q → 0 < dot a a →
      0 < proportional q a ∧ 0 < integralGain q a ∧ 0 < derivative q a ∧
      dot a (optimum a z b) = b ∧
      (∀ j, q * (optimum a z b j - z j) + optimalMultiplier q a z b * a j = 0) ∧
      (∀ x : V → ℝ, dot a x = b →
        (∑ j, (x j - z j) ^ 2) =
          (∑ j, (optimum a z b j - z j) ^ 2) + ∑ j, (x j - optimum a z b j) ^ 2) ∧
      ∀ u : State V,
        (∀ j, Tendsto (fun n => (run q a z b u n).point j) atTop (𝓝 (optimum a z b j))) ∧
        Tendsto (fun n => (run q a z b u n).multiplier) atTop (𝓝 (optimalMultiplier q a z b)) := by
  sorry

end

end OMA.S_mo_259475
