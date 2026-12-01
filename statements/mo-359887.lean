import Mathlib
/-!
# Flat semiconcavity for a finite Hopf–Lax envelope
For the flat Hamilton–Jacobi model in the question, consider the lower
envelope of finitely many quadratic actions (x−bᵢ)²/(4t)+aᵢ. It obeys
the sharp second-difference bound h²/(2t), corresponding to the Hessian
bound 1/(2t), independently of the sources and their weights.
Source: https://mathoverflow.net/questions/359887
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_359887
noncomputable def envelope (n : ℕ) (a b : Fin (n+1) → ℝ) (t x : ℝ) : ℝ :=
  Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ (fun i => a i + (x-b i)^2/(4*t))

theorem main : ∀ (n : ℕ) (a b : Fin (n+1) → ℝ) (t x h : ℝ), 0<t →
  envelope n a b t (x+h) + envelope n a b t (x-h) - 2*envelope n a b t x ≤ h^2/(2*t) := by sorry
end OMA.S_mo_359887