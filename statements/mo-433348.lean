import Mathlib

/-! # Is the limit of compound Poisson random variables a compound Poisson r.v.?
https://mathoverflow.net/questions/433348

A sufficient parameter condition: convergence of the intensities to a finite rate and weak convergence of the jump laws. Laws are specified via their characteristic functions.
-/
namespace OMA.S_mo_433348
open MeasureTheory Filter Topology

noncomputable def HasCPLaw (P : ProbabilityMeasure ℝ) (r : NNReal) (J : ProbabilityMeasure ℝ) : Prop :=
  ∀ t : ℝ, charFun P.toMeasure t = Complex.exp ((r : ℝ) * (charFun J.toMeasure t - 1))

theorem main : ∀ (X : ℕ → ProbabilityMeasure ℝ) (Y : ProbabilityMeasure ℝ)
    (ν : Measure ℝ) (r : ℕ → NNReal) (J : ℕ → ProbabilityMeasure ℝ)
    (a : NNReal) (Q : ProbabilityMeasure ℝ),
    ν {0} = 0 →
    (∀ t : ℝ, Integrable (fun x : ℝ => Complex.exp (Complex.I * t * x) - 1) ν) →
    (∀ t : ℝ, charFun Y.toMeasure t = Complex.exp (∫ x : ℝ, (Complex.exp (Complex.I * t * x) - 1) ∂ν)) →
    (∃ n m, X n ≠ X m) → (∀ n, HasCPLaw (X n) (r n) (J n)) →
    Tendsto X atTop (𝓝 Y) → Tendsto r atTop (𝓝 a) → Tendsto J atTop (𝓝 Q) →
    HasCPLaw Y a Q := by sorry
end OMA.S_mo_433348
