import Mathlib
open MeasureTheory Set Filter
open scoped Topology

namespace OMA.S_mo_409488

/-- Integrating the half-line Fokker–Planck equation from MathOverflow
409488 yields `m'(t) = -pₓ(t,0)/(1+m(t))²` when differentiation under the
integral is valid and the density and its spatial derivative vanish at
infinity. The interchange of time derivative and integral is a hypothesis.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (m f q r : ℝ → ℝ) (t : ℝ) (hf : ∀ x ∈ Ici 0, HasDerivAt f (q x) x) (hq : ∀ x ∈ Ici 0, HasDerivAt q (r x) x) (hqi : IntegrableOn q (Ioi 0)) (hri : IntegrableOn r (Ioi 0)) (hflim : Tendsto f atTop (𝓝 0)) (hqlim : Tendsto q atTop (𝓝 0)) (hf0 : f 0 = 0) (hm : HasDerivAt m (∫ x in Ioi (0 : ℝ), r x/(1+m t)^2 - q x) t),
    HasDerivAt m (-(q 0)/(1+m t)^2) t := by
  sorry

end OMA.S_mo_409488
