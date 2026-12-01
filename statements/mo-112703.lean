import Mathlib

/-!
# Deciding whether or not an exponentially distributed random variable exists in a set via the use of a "black box" function
[Source](https://mathoverflow.net/questions/112703)
-/

namespace OMA.S_mo_112703

open MeasureTheory ProbabilityTheory Set

/-- Distribution of a single sample from the black box `f`: pick `i : Fin N` uniformly at
random and draw from the exponential distribution with rate `rates i`. -/
noncomputable def blackBoxMeasure {N : ℕ} (rates : Fin N → ℝ) : Measure ℝ :=
  ((N : ENNReal)⁻¹) • ∑ i : Fin N, expMeasure (rates i)

/-- Joint distribution of `M` independent samples from the black box `f`. -/
noncomputable def sampleMeasure {N : ℕ} (rates : Fin N → ℝ) (M : ℕ) : Measure (Fin M → ℝ) :=
  Measure.pi (fun _ : Fin M => blackBoxMeasure rates)

/-- Decision rule accepting `x_q ∈ X` when at least one of the `M` samples exceeds `t`. -/
def acceptRegion (M : ℕ) (t : ℝ) : Set (Fin M → ℝ) :=
  {y | ∃ j : Fin M, t < y j}

/-- Explicit number of samples from `f` sufficient to decide `x_q ∈ X` with error probability at
most `δ` (confidence at least `1 - δ`), given set size `N ≥ 1` and separation factor `w ∈ (0, 1)`. -/
noncomputable def sampleCount (N : ℕ) (w δ : ℝ) : ℕ :=
  let L : ℝ := (N : ℝ) * Real.log (1 / δ) + 1
  Nat.ceil (L * (2 * L / δ) ^ (w / (1 - w)))

/-- Explicit threshold `t > 0` for the maximum-sample test. -/
noncomputable def threshold (N : ℕ) (lq w δ : ℝ) : ℝ :=
  let L : ℝ := (N : ℝ) * Real.log (1 / δ) + 1
  (w / (1 - w)) * Real.log (2 * L / δ) / lq

theorem main :
    ∀ (N : ℕ), 0 < N →
    ∀ (lq w δ : ℝ), 0 < lq → 0 < w → w < 1 → 0 < δ → δ < 1 →
      let M := sampleCount N w δ
      let t := threshold N lq w δ
      MeasurableSet (acceptRegion M t) ∧
      (∀ (rates : Fin N → ℝ),
        (∀ i, lq ≤ rates i * w) →
        (sampleMeasure rates M).real (acceptRegion M t) ≤ δ) ∧
      (∀ (rates : Fin N → ℝ),
        (∀ i, 0 < rates i) →
        (∃ i₀, rates i₀ = lq) →
        (∀ i, rates i ≠ lq → lq ≤ rates i * w) →
        (sampleMeasure rates M).real (acceptRegion M t)ᶜ ≤ δ) := by
  sorry

end OMA.S_mo_112703
