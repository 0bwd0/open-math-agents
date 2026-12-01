import Mathlib
/-! # Sufficient condition for convex conjugate to be second-order differentiable
https://mathoverflow.net/questions/344658 -/
namespace OMA.S_mo_344658
open Set
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def conjugate {n : ℕ} (C : Set (E n)) (f : E n → ℝ) (y : E n) : ℝ :=
  sSup ((fun x => inner ℝ x y - f x) '' C)
/-- Use a smooth field of supporting slopes on an open part of the domain. If it covers
all slopes and has nonsingular derivative, the constrained conjugate is smooth. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ (C U : Set (E n)) (f : E n → ℝ) (G : E n → E n),
    IsClosed C → ConvexOn ℝ C f → LowerSemicontinuousOn f C → IsOpen U → U ⊆ C →
    ContDiffOn ℝ ⊤ f U → ContDiffOn ℝ ⊤ G U →
    (∀ x ∈ U, ∀ z ∈ C, f x + inner ℝ (z - x) (G x) ≤ f z) →
    (∀ y, ∃ x ∈ U, G x = y) →
    (∀ x ∈ U, ∃ A : E n ≃L[ℝ] E n, HasFDerivAt G (A : E n →L[ℝ] E n) x) →
    ContDiff ℝ ⊤ (conjugate C f) := by sorry
end OMA.S_mo_344658
