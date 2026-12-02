import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A direct first-jump derivation of the bounded-rate Markov generator

Source: https://mathoverflow.net/questions/451059

Condition on the first holding time and the first destination.
The strong Markov property gives the first-jump integral identity recorded
in Model. In the countable-state chain in the question it follows by
summing the post-jump expectations against the destination probabilities
and integrating the exponential holding density. An absorbing state has
zero density and constant evolution. With a bounded reward and jump rates,
the identity gives a uniform quadratic expansion and hence the generator
limit directly.

The Lean model uses the first-jump identity as a hypothesis and treats
arbitrary post-jump probability measures.
-/

open MeasureTheory Set Filter
open scoped Interval Topology

namespace FirstJumpGenerator

noncomputable section

def density (rate s : ℝ) : ℝ := rate * Real.exp (-(rate*s))

def departed (rate t : ℝ) : ℝ := 1 - Real.exp (-(rate*t))

structure Model (S : Type*) [MeasurableSpace S] where
  rate : S → ℝ
  ceiling : ℝ
  amplitude : ℝ
  jump : S → Measure S
  reward : S → ℝ
  evolution : ℝ → S → ℝ
  ceiling_nonnegative : 0 ≤ ceiling
  amplitude_nonnegative : 0 ≤ amplitude
  rate_range : ∀ x, 0 ≤ rate x ∧ rate x ≤ ceiling
  probability : ∀ x, IsProbabilityMeasure (jump x)
  reward_measurable : Measurable reward
  evolution_measurable : ∀ t, Measurable (evolution t)
  reward_bound : ∀ x, |reward x| ≤ amplitude
  evolution_bound : ∀ t x, |evolution t x| ≤ amplitude
  time_integrable : ∀ x t, 0 ≤ t → IntervalIntegrable
    (fun s => density (rate x) s * ∫ y, evolution (t-s) y ∂jump x) volume 0 t
  first_jump : ∀ x t, 0 ≤ t → evolution t x =
    Real.exp (-(rate x*t))*reward x +
      ∫ s in 0..t, density (rate x) s * ∫ y, evolution (t-s) y ∂jump x

def average {S : Type*} [MeasurableSpace S] (m : Model S) (x : S) (g : S → ℝ) : ℝ :=
  ∫ y, g y ∂m.jump x

def generator {S : Type*} [MeasurableSpace S] (m : Model S) (x : S) : ℝ :=
  m.rate x * (average m x m.reward - m.reward x)

end

end FirstJumpGenerator

namespace OMA.S_mo_451059

open FirstJumpGenerator

theorem main :
    ∀ (S : Type*) [MeasurableSpace S] (m : Model S),
      (∀ x t, 0 ≤ t → |m.evolution t x - m.reward x - t * generator m x| ≤
        m.amplitude * ((m.rate x)^2 + m.rate x * m.ceiling) * t^2) ∧
      (∀ x t, 0 < t →
        |(m.evolution t x - m.reward x) / t - generator m x| ≤
          2 * m.amplitude * m.ceiling^2 * t) ∧
      (∀ x, Tendsto (fun t => (m.evolution t x - m.reward x)/t)
        (𝓝[>] (0 : ℝ)) (𝓝 (generator m x))) := by
  sorry

end OMA.S_mo_451059
