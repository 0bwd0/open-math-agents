import Mathlib

/-!
Source: https://mathoverflow.net/questions/322648
Formalization: AI-generated with Codex, submitted by @Genbox.

On the trivial real line bundle over the circle, multiplication by sin θ is a smooth endomorphism that is not invariant under the circle reflection θ ↦ -θ. This formalizes its smooth periodic representative and an explicit point of noninvariance; vector-bundle and coordinate-covariance notions are not formalized.
-/
namespace OMA.S_mo_322648

theorem main : ContDiff ℝ ⊤ Real.sin ∧ Function.Periodic Real.sin (2 * Real.pi) ∧
    Real.sin (-(Real.pi / 2)) ≠ Real.sin (Real.pi / 2) := by sorry

end OMA.S_mo_322648