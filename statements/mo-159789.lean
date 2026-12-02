import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp worst-case localization under noisy function evaluations

Source: https://mathoverflow.net/questions/159789

The oracle adds independent uniform noise on [0,1] to each queried value,
one of the noise models specified in the question. A policy starts with
a random seed and may update its full state using each noisy reply before
choosing its next query. Query and output locations can be any points in
the plane.

For every finite number of queries and every such policy, its worst-case
expected Euclidean location error, even clipped at twice the promised
radius R, is at least R. The estimate that always outputs the center
achieves R as a worst-case upper bound. Strict convexity alone therefore
gives no finite-query worst-case improvement in location error.
-/

namespace OMA.S_mo_159789

open MeasureTheory Set

abbrev Point := ℝ × ℝ

noncomputable def separation (x y : Point) : ℝ :=
  Real.sqrt ((x.1 - y.1)^2 + (x.2 - y.2)^2)

structure Policy (Ω : Type*) [MeasurableSpace Ω] where
  query : ℕ → Ω → Point
  update : ℕ → Ω × ℝ → Ω
  output : Ω → Point
  measurable_query : ∀ t, Measurable (query t)
  measurable_update : ∀ t, Measurable (update t)
  measurable_output : Measurable output

def centerPolicy {Ω : Type*} [MeasurableSpace Ω] : Policy Ω where
  query := fun _ _ => (0, 0)
  update := fun _ s => s.1
  output := fun _ => (0, 0)
  measurable_query := fun _ => measurable_const
  measurable_update := fun _ => measurable_fst
  measurable_output := measurable_const

noncomputable def noise : Measure ℝ := volume.restrict (Ioc 0 1)

noncomputable def average {Ω : Type*} [MeasurableSpace Ω]
    (p : Policy Ω) (f : Point → ℝ) (loss : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => loss
  | t + 1 => fun s => ∫ u, average p f loss t
      (p.update t (s, f (p.query t s) + u)) ∂noise

noncomputable def clippedLoss (R : ℝ) (estimate x : Point) : ℝ :=
  min (separation estimate x) (2 * R)

noncomputable def risk {Ω : Type*} [MeasurableSpace Ω] (seed : Measure Ω)
    (p : Policy Ω) (k : ℕ) (R : ℝ) (f : Point → ℝ) (minimizer : Point) : ℝ :=
  ∫ s, average p f (fun q => clippedLoss R (p.output q) minimizer) k s ∂seed

theorem main :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (seed : Measure Ω) [IsProbabilityMeasure seed]
      (p : Policy Ω) (k : ℕ) (R δ : ℝ), 0 < R → 0 < δ →
      ∃ (f : Point → ℝ) (x : Point),
        Continuous f ∧ StrictConvexOn ℝ univ f ∧
        (∀ y, y ≠ x → f x < f y) ∧ separation (0, 0) x = R ∧
        R - δ ≤ risk seed p k R f x) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (seed : Measure Ω) [IsProbabilityMeasure seed]
      (k : ℕ) (R : ℝ) (f : Point → ℝ) (x : Point),
      separation (0, 0) x ≤ R → risk seed centerPolicy k R f x ≤ R) := by
  sorry

end OMA.S_mo_159789
