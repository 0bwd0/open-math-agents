import Mathlib
/-! # Convergence of gPC expansions for random variables in the total variation distance
https://mathoverflow.net/questions/337541

A bounded-support counterexample. We quantify over *all* sequences of polynomial
truncations, so the obstruction applies independently of the orthogonal basis
and hence also to the Fourier coefficients of the gPC expansion.
-/
namespace OMA.S_mo_337541
open MeasureTheory Set
noncomputable def lawZ : Measure ℝ := volume.restrict (Ioc 0 1)
noncomputable def response (x : ℝ) : ℝ := if x ≤ 1/2 then 0 else 1

def TVConverges (ν : ℕ → Measure ℝ) (ρ : Measure ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ s : Set ℝ, MeasurableSet s →
    |(ν n s).toReal - (ρ s).toReal| < ε

theorem main : IsProbabilityMeasure lawZ ∧ lawZ ≪ volume ∧
    (∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) lawZ) ∧
    Measurable response ∧ Integrable (fun x : ℝ => response x ^ 2) lawZ ∧
    ∀ P : ℕ → Polynomial ℝ, ¬ TVConverges
      (fun n => lawZ.map (fun x => (P n).eval x)) (lawZ.map response) := by sorry
end OMA.S_mo_337541
