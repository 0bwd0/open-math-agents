import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Real.Basic

/-!
# Validity and separation of the MILP3 lot-sizing cut

Source: https://mathoverflow.net/questions/389566/whats-the-meaning-of-this-inequality-in-the-lot-sizing-and-scheduling-problem

The source asks about inequality (11) in the cited discrete single-machine
lot-sizing and scheduling formulation. The inequality is valid for binary
readiness decisions but may cut off a feasible point of the MILP2 linear relaxation.

We use half-open intervals in the definitions. On the source's interval [t,l],
p is the total number of units demanded, and the early readiness sum ends at
t+p-1. The two start-up sums in (11) have been combined: the subtraction
t+p-u is natural-number truncated subtraction, so it vanishes on the later
range u ≥ t+p. The first conclusion proves validity from the per-item
stock-flow, unit-capacity, readiness and start-up conditions. These conditions
follow from the integer formulation. The second gives separation in the full
two-item, four-period MILP2 relaxation, including the machine readiness and
changeover equations.
-/

namespace OMA.S_mo_389566

open scoped BigOperators

def unitDemand (d : ℕ → Bool) (u : ℕ) : ℕ :=
  if d u then 1 else 0

def demand (d : ℕ → Bool) (a b : ℕ) : ℕ :=
  ∑ u ∈ Finset.Ico a b, unitDemand d u

noncomputable def cut (d : ℕ → Bool) (stock ready startup : ℕ → ℝ)
    (t l : ℕ) : ℝ :=
  let p := demand d t (l + 1)
  stock (t - 1) +
    (∑ u ∈ Finset.Ico t (t + p), ready u) +
    ∑ u ∈ Finset.Ico (t + 1) (l + 1),
      ((demand d u (l + 1) : ℝ) - ((t + p - u : ℕ) : ℝ)) * startup u

def ItemFeasible (l : ℕ) (d : ℕ → Bool)
    (production stock ready startup : ℕ → ℝ) : Prop :=
  (∀ u ≤ l, 0 ≤ stock u) ∧
  ∀ u, 1 ≤ u → u ≤ l →
    stock (u - 1) + production u = (unitDemand d u : ℝ) + stock u ∧
    production u ≤ ready u ∧
    (ready u = 0 ∨ ready u = 1) ∧
    0 ≤ startup u ∧ ready u - ready (u - 1) ≤ startup u

structure Data (m : ℕ) where
  demands : Fin m → ℕ → Bool
  production : Fin m → ℕ → ℝ
  stock : Fin m → ℕ → ℝ
  ready : Fin m → ℕ → ℝ
  startup : Fin m → ℕ → ℝ
  shutdown : Fin m → ℕ → ℝ
  switch : Fin m → Fin m → ℕ → ℝ

def RelaxedFeasible {m : ℕ} (N : ℕ) (data : Data m) : Prop :=
  (∀ i, data.stock i 0 = 0) ∧
  (∀ u ≤ N, (∑ i, data.ready i u) = 1 ∧
    ∀ i, 0 ≤ data.stock i u ∧ 0 ≤ data.ready i u ∧ data.ready i u ≤ 1 ∧
      0 ≤ data.shutdown i u ∧ data.shutdown i u ≤ 1) ∧
  ∀ u, 1 ≤ u → u ≤ N → ∀ i,
    data.stock i (u - 1) + data.production i u =
      (unitDemand (data.demands i) u : ℝ) + data.stock i u ∧
    0 ≤ data.production i u ∧ data.production i u ≤ data.ready i u ∧
    0 ≤ data.startup i u ∧ data.startup i u ≤ 1 ∧
    (∀ j, 0 ≤ data.switch i j u) ∧
    (∑ j, data.switch j i u) = data.ready i u ∧
    (∑ j, data.switch i j u) = data.ready i (u - 1) ∧
    data.ready i u - data.startup i u = data.switch i i u ∧
    data.ready i (u - 1) - data.shutdown i (u - 1) = data.switch i i u

theorem main :
    (∀ (t l : ℕ) (d : ℕ → Bool) (production stock ready startup : ℕ → ℝ),
      1 ≤ t → t ≤ l → d t = true → ItemFeasible l d production stock ready startup →
      (demand d t (l + 1) : ℝ) ≤ cut d stock ready startup t l) ∧
    ∃ data : Data 2, RelaxedFeasible 4 data ∧ data.demands 0 2 = true ∧
      cut (data.demands 0) (data.stock 0) (data.ready 0) (data.startup 0) 2 4 <
        (demand (data.demands 0) 2 5 : ℝ) := by
  sorry

end OMA.S_mo_389566
