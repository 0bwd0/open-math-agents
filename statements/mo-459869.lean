import Mathlib
/-! # How to sample uniformly over a polytope knowing its vertex presentation?
https://mathoverflow.net/questions/459869 -/
namespace OMA.S_mo_459869
open Set MeasureTheory
noncomputable def weights (m : ℕ) : Measure (Fin m → ℝ) :=
  (Measure.pi (fun _ => (volume : Measure ℝ))).restrict (univ.pi (fun _ => Icc 0 1))
noncomputable def sample {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (v : Fin m → E) (w : Fin m → ℝ) : E := (∑ i, w i)⁻¹ • ∑ i, w i • v i
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [Nontrivial E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (m : ℕ) (_ : 1 ≤ m) (v : Fin m → E) (_ : Function.Injective v),
    let P := convexHull ℝ (range v)
    (interior P).Nonempty → P.extremePoints ℝ = range v →
    (weights m).map (sample v) = (volume P)⁻¹ • volume.restrict P := by sorry
end OMA.S_mo_459869
