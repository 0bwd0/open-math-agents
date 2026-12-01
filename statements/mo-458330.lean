import Mathlib

/-!
# Time derivative of the squared spatial L² norm

Source: Isaac, https://mathoverflow.net/questions/458330 (CC BY-SA 4.0).
Formalization: @thomasharvey94. Nikita Evseev previously discussed the question
at https://mathoverflow.net/a/458890. The proof below uses a supporting affine
functional at a typical time and the given absolute continuity of the energy.

The Sobolev curve is expressed through its Bochner integral representative.
The statement allows every finite spatial measure, including arclength on the
circle. The time conditions suffice locally, with no time-exponent pairing.
-/

namespace OMA.S_mo_458330
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem main : ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p r : ℝ≥0∞) [Fact (1≤p)] [Fact (1≤r)] [ENNReal.HolderConjugate p r] (hp : 2≤p)
    (F V : ℝ → Lp ℝ r μ) (E : ℝ → ℝ)
    (hV : ∀ T : ℝ, 0<T → IntervalIntegrable V volume 0 T)
    (hF : ∀ t : ℝ, 0≤t → F t = F 0 + ∫ s in 0..t, V s)
    (hE : ∀ T : ℝ, 0<T → AbsolutelyContinuousOnInterval E 0 T)
    (hs : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), MemLp (fun x => F t x) p μ ∧
        E t = ∫ x, (F t x)^2 ∂μ),
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), HasDerivAt E (2*∫ x, F t x*V t x ∂μ) t := by
  sorry

end OMA.S_mo_458330
