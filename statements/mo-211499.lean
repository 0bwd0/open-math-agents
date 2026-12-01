import Mathlib

namespace OMA.S_mo_211499

/-- The periodic function `1 - cos x` is a nonzero sum of a constant
Laplacian eigenfunction and a frequency-one eigenfunction, yet both it and
its derivative vanish at `0`. This is the one-dimensional flat-circle
model relevant to MathOverflow 211499. The quotient circle, its Laplacian
and the Hausdorff-dimension conclusion are not formalized here.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    (∀ x : ℝ, HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin x) x ∧
      HasDerivAt (fun t : ℝ => -Real.cos t) (Real.sin x) x ∧
      HasDerivAt Real.sin (Real.cos x) x) ∧
    Function.Periodic (fun x : ℝ => 1 - Real.cos x) (2*Real.pi) ∧
    (1 - Real.cos 0 = 0 ∧ Real.sin 0 = 0 ∧ 1 - Real.cos Real.pi = 2) := by
  sorry

end OMA.S_mo_211499