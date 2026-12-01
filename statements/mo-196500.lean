import Mathlib

/-! # Equivalence of two non-degenerate Gaussian measures on Banach space
https://mathoverflow.net/questions/196500
-/
namespace OMA.S_mo_196500
open MeasureTheory ProbabilityTheory
abbrev Time := Set.Icc (0 : ℝ) 1
abbrev Path := {x : C(Time, ℝ × ℝ) // x 0 = 0}
instance : MeasurableSpace Path := borel Path
instance : BorelSpace Path := ⟨rfl⟩

/-- Standardize by the square root of elapsed time, and project onto `(a,b)`. -/
noncomputable def inc (a b : ℝ) (s t : Time) (x : Path) : ℝ :=
  (a * ((x.val t).1 - (x.val s).1) + b * ((x.val t).2 - (x.val s).2)) /
    Real.sqrt (t.val - s.val)

/-- Brownian increment laws with unit marginal variances and correlation `r`:
all projections are centered Gaussian, with independent successive increments. -/
def BrownianLaw (r : ℝ) (μ : Measure Path) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ a b : ℝ,
    (∀ s t : Time, s < t → HasLaw (inc a b s t)
      (gaussianReal 0 (a*a + 2*r*a*b + b*b).toNNReal) μ) ∧
    (∀ u : ℕ → Time, StrictMono u → iIndepFun (fun n => inc a b (u n) (u (n+1))) μ)

theorem main : ∀ (ρ : ℝ), 0 < ρ → ρ < 1 → ∀ μ ν : Measure Path,
    BrownianLaw 0 μ → BrownianLaw ρ ν → Measure.MutuallySingular μ ν := by sorry
end OMA.S_mo_196500
