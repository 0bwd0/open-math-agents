import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2 of wpc-yang-mills-existence-and-mass-gap
-- Credit: @JingyuanZhao

/-!
# Wilson-Layer / Reconstruction Split of wpc-yang-mills-existence-and-mass-gap.R1.H2

The open core of the Yang-Mills problem (step `R1.H2`) asks, for every simple
gauge group, to *construct at once* a Wilson family `C`, its continuum
hierarchy `T`, and the spectral mass-gap condition. This reduction separates
the two parts that are mathematically distinct:

- **`H1` (constructible layer).** A regular Wilson lattice family exists for
  every simple gauge group. This is explicit construction work: one takes
  `period = denominator = (N ↦ N + 1)`, the constant insertion, and the
  probability Haar measure on the compact group `g.image`; the regularity
  axioms (running, continuous, invariant, localSupport) then close.

- **`H2` (reduced open leaf).** *Given* that some regular Wilson family
  exists for `g`, build the hierarchy `T` with its OPE, curvature-field
  content, translation-stress tensor, and the discrete spectral mass gap.
  This isolates the genuinely open content (Wightman reconstruction from the
  lattice theory plus the non-free short-distance interaction) from the
  explicit lattice layer.

Together `H1 → H2` reassemble `R1.H2` by composition.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2

/-- A regular Wilson lattice family exists for every simple gauge group.

    Blueprint (constructible, to be filled in by the H1 proof): take
    `period = denominator = (N ↦ N + 1)` (strictly monotone, so `mesh N = 1/(N+1)`),
    `beta N p = (log(1/(N+1)))⁻¹` (running ratio = 1, slope 1), `insertion ≡ 1`
    (continuous / invariant / localSupport trivial), and a probability Haar measure
    on the compact group `g.image` (obtained by normalizing Mathlib's
    `Measure.haar`; compactness of `g.image` follows from Heine-Borel on
    `U(n+1)` plus `g.image` being a closed subgroup). -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    ∃ C : WilsonFamily g, WilsonRegularity C

/-- From the existence of a regular Wilson family for `g`, reconstruct the
full hierarchy with OPE, curvature-field content, translation-stress tensor,
and the discrete spectral mass-gap condition. -/
def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T ∧
      ∃ k m : ℕ,
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0 ∧
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} ≠ 0

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1.H2 :=
  fun h1 h2 g hn hg => h2 g hn hg (h1 g hn hg)

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2
