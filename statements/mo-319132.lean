import Mathlib

/-!
# About a pattern of hitting times for a simple random walk
[Source](https://mathoverflow.net/questions/319132)
-/

namespace OMA.S_mo_319132

open MeasureTheory
open scoped ENNReal

/-- Product probability measure on infinite sequences of i.i.d. uniform steps in `{-1, 1}`. -/
noncomputable def walkMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)

/-- Position at time `n` of the simple random walk starting at `0`. -/
def walk (ω : ℕ → Bool) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, if ω i then (1 : ℤ) else -1

/-- First hitting time of `k : ℤ` by the simple random walk, in `ℕ∞`. -/
noncomputable def hitTime (ω : ℕ → Bool) (k : ℤ) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = n ∧ walk ω m = k}

theorem main : ∀ N : ℕ, 0 < N →
    walkMeasure {ω | hitTime ω (N : ℤ) < hitTime ω (-(N : ℤ)) ∧
      hitTime ω (-((N : ℤ) - 1)) < hitTime ω ((N : ℤ) + 1)} =
      ((2 * N : ℕ) : ℝ≥0∞)⁻¹ := by
  sorry

end OMA.S_mo_319132
