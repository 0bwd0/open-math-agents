import Mathlib

/-! # Minimum of random walks
Source: https://mathoverflow.net/questions/432513

An exact finite-horizon model for the minimum of independent walks whose
increments have the chi-squared distribution with one degree of freedom.
-/
namespace OMA.S_mo_432513
open ProbabilityTheory MeasureTheory

noncomputable def incLaw : Measure ℝ := gammaMeasure (1/2) (1/2)

noncomputable def pos {N : ℕ} (x : Fin N → ℝ) (n : ℕ) : ℝ :=
  ∑ j : Fin N, if j.val < n then x j else 0

theorem main :
    ∀ (N M : ℕ) (hM : 0 < M) (T : Finset (Fin (N+1))) (b : Fin (N+1) → ℝ),
      (Measure.pi (fun _ : Fin M => Measure.pi (fun _ : Fin N => incLaw)))
        {x | ∀ n ∈ T, b n < Finset.univ.inf' (by exact ⟨⟨0, hM⟩, Finset.mem_univ _⟩) (fun i => pos (x i) n.val)} =
      ((Measure.pi (fun _ : Fin N => incLaw))
        {y | ∀ n ∈ T, b n < pos y n.val}) ^ M := by sorry

end OMA.S_mo_432513
