import Mathlib

/-!
Source: https://mathoverflow.net/questions/434969

The question asks why Villani's conditional integral defines a measurable version of
a potential on the second marginal, even though no global integrability assumption
is available. The coupling has marginals μ and ν. A Markov kernel κ from Y to X
is a disintegration over ν precisely when the measure built from ν and κ is the
coupling with its coordinates interchanged. The cost is finite and nonnegative.
The potentials take extended real values with positive infinity excluded, and are
finite on the specified set of full measure. There their difference is an ordinary
real difference. For integration we use the real representative of ψ, with value
zero at negative infinity. On exceptional fibers the Bochner integral uses its
standard zero value when the representative is not integrable. The conclusion
includes integrability on almost every
fiber, so the stated conditional integral is an ordinary finite integral there.

MathOverflow had discussion in the comments and no posted answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_434969

open MeasureTheory ProbabilityTheory

theorem main : ∀ (X Y : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (π : Measure (X × Y)) [IsProbabilityMeasure π], π.fst = μ → π.snd = ν →
    ∀ (κ : Kernel Y X) [IsMarkovKernel κ], ν ⊗ₘ κ = π.map Prod.swap →
    ∀ (c : X × Y → NNReal) (ψ : X → EReal) (φ : Y → EReal),
    Measurable c → Measurable ψ → (∀ x, ψ x ≠ ⊤) → (∀ y, φ y ≠ ⊤) →
    ∀ S : Set (X × Y), IsSigmaCompact S → π S = 1 →
    (∀ p ∈ S, ψ p.1 ≠ ⊥ ∧ φ p.2 ≠ ⊥ ∧ (φ p.2).toReal - (ψ p.1).toReal = c p) →
    let f := fun y x => (ψ x).toReal + (c (x, y) : ℝ)
    let Φ := fun y => ((∫ x, f y x ∂κ y : ℝ) : EReal)
    Measurable Φ ∧ ∀ᵐ y ∂ν, Integrable (f y) (κ y) ∧ Φ y = φ y := by
  sorry

end OMA.S_mo_434969
