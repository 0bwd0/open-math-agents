import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Minimum-variance perfect matching by ordinary minimum-cost matching

Source: https://mathoverflow.net/questions/472535/calculating-variance-minimal-perfect-matchings

A perfect matching has a fixed number of edges, so minimizing the sum of
squared deviations from the mean is equivalent to minimizing its variance.
The theorem applies to any nonempty feasible family of nonempty subsets.

List the distinct edge weights. Use the weights themselves and two quadratic
grids on each gap between adjacent weights. For each center c, solve one
ordinary minimum-cost problem with edge cost (w(e)-c)^2. The best variance
among the returned matchings is within a factor 1+4/r^2 of optimal, using at
most (2r+3) times the number of distinct weights in calls. A mean in a gap
[a,b] has variance at least (mean-a)(b-mean), which makes the local grid
sizes independent of matching cardinality and numerical magnitude.

Also, for nonnegative integer weights at most B and p edges per feasible
subset, the p*B+1 possible means give a deterministic exact algorithm.
Signed integer weights can first be translated by their minimum.

The source cites Katoh's approximation methods and an algebraic
pseudopolynomial algorithm. The bounds here concern these explicit
deterministic grids and calls to an ordinary minimum-weight oracle.
-/

open Finset
open scoped BigOperators

namespace OMA.S_mo_472535

noncomputable section

def centerCost {E : Type*} (w : E → ℝ) (s : Finset E) (c : ℝ) : ℝ :=
  ∑ e ∈ s, (w e - c) ^ 2

def centerMean {E : Type*} (w : E → ℝ) (s : Finset E) : ℝ :=
  (∑ e ∈ s, w e) / s.card

def varianceSum {E : Type*} (w : E → ℝ) (s : Finset E) : ℝ :=
  centerCost w s (centerMean w s)

def Adjacent (weights : Finset ℝ) (a b : ℝ) : Prop :=
  a ∈ weights ∧ b ∈ weights ∧ a < b ∧ ∀ z ∈ weights, z ≤ a ∨ b ≤ z

open Classical in
def adjacentPairs (weights : Finset ℝ) : Finset (ℝ × ℝ) :=
  (weights.product weights).filter fun p => Adjacent weights p.1 p.2

def pointOnHalf (r j : ℕ) : ℝ := ((j : ℝ) / (r : ℝ)) ^ 2 / 2

def gapPoint (r j : ℕ) (side : Bool) (a b : ℝ) : ℝ :=
  a + (b - a) * (if side then 1 - pointOnHalf r j else pointOnHalf r j)

open Classical in
def gapGrid (r : ℕ) (a b : ℝ) : Finset ℝ :=
  ((range (r + 1)).product (univ : Finset Bool)).image fun p => gapPoint r p.1 p.2 a b

open Classical in
def centers (r : ℕ) (weights : Finset ℝ) : Finset ℝ :=
  weights ∪ (adjacentPairs weights).biUnion (fun p => gapGrid r p.1 p.2)

open Classical in
def integerCenters (p B : ℕ) : Finset ℝ :=
  (range (p * B + 1)).image fun k : ℕ => (k : ℝ) / (p : ℝ)

theorem main :
    (∀ (r : ℕ) (W : Finset ℝ), (centers r W).card ≤ W.card * (2 * (r + 1) + 1)) ∧
    (∀ {E : Type*} (w : E → ℝ) (W : Finset ℝ)
      (F : Set (Finset E)), F.Nonempty →
      (∀ s ∈ F, s.Nonempty ∧ ∀ e ∈ s, w e ∈ W) →
      ∀ (r : ℕ), 0 < r → ∀ (solve : ℝ → Finset E),
      (∀ c ∈ centers r W, solve c ∈ F ∧
        ∀ s ∈ F, centerCost w (solve c) c ≤ centerCost w s c) →
      ∃ c ∈ centers r W, solve c ∈ F ∧
        ∀ s ∈ F, varianceSum w (solve c) ≤ (1 + 4/(r : ℝ)^2) * varianceSum w s) ∧
    (∀ p B : ℕ, (integerCenters p B).card ≤ p*B+1) ∧
    (∀ {E : Type*} (w : E → ℕ) (p B : ℕ), 0 < p →
      ∀ (F : Set (Finset E)), F.Nonempty →
      (∀ s ∈ F, s.card = p ∧ ∀ e ∈ s, w e ≤ B) →
      ∀ (solve : ℝ → Finset E),
      (∀ c ∈ integerCenters p B, solve c ∈ F ∧ ∀ s ∈ F,
        centerCost (fun e => (w e : ℝ)) (solve c) c ≤ centerCost (fun e => (w e : ℝ)) s c) →
      ∃ c ∈ integerCenters p B, solve c ∈ F ∧
        ∀ s ∈ F, varianceSum (fun e => (w e : ℝ)) (solve c) ≤ varianceSum (fun e => (w e : ℝ)) s) := by
  sorry

end

end OMA.S_mo_472535
