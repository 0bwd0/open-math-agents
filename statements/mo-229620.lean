import Mathlib
/-! # A connection between basic hypergeometric series and number theory
https://mathoverflow.net/questions/229620

Using the Diophantine formula for the radius given in the question, all non-Liouville irrationals belong to the radius-one set, and this holds almost everywhere in the angle parameter.
-/
namespace OMA.S_mo_229620
open Filter MeasureTheory
noncomputable def radius (ω : ℝ) : ℝ :=
  liminf (fun n : ℕ => |(n : ℝ) * ω - ↑(round ((n : ℝ) * ω))| ^ (1 / (n : ℝ))) atTop

theorem main : (∀ ω : ℝ, Irrational ω → ¬ Liouville ω → radius ω = 1) ∧
    (∀ᵐ ω : ℝ, Irrational ω ∧ radius ω = 1) := by sorry
end OMA.S_mo_229620
