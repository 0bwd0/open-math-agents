import Mathlib

/-! # Is there a relation between the Hessian matrix and the structure tensor?
https://mathoverflow.net/questions/235774 -/
namespace OMA.S_mo_235774
open MeasureTheory
abbrev Plane := ℝ × ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
noncomputable def partialD (i : Fin 2) (f : Plane → ℝ) (p : Plane) : ℝ :=
  if i = 0 then deriv (fun x => f (x,p.2)) p.1 else deriv (fun y => f (p.1,y)) p.2
noncomputable def H (f : Plane → ℝ) (p : Plane) : Mat := fun i j => partialD i (partialD j f) p
noncomputable def ST (w f : Plane → ℝ) (p : Plane) : Mat := fun i j =>
  ∫ q : Plane, w q * (partialD i f (p-q) * partialD j f (p-q))
/-- For any normalized smoothing kernel (including the Gaussian) the entire structure tensor field cannot determine even the Hessian trace at the origin, and the Hessian field cannot determine the structure tensor there. Finite second moments ensure that the quadratic test images have well-defined averages. -/
theorem main : ∀ w : Plane → ℝ, (∀ q, 0 ≤ w q) → Integrable w → (∫ q, w q) = 1 →
    Integrable (fun q : Plane => w q * (q.1^2 + q.2^2)) →
    (¬ ∃ F : (Plane → Mat) → ℝ, ∀ f : Plane → ℝ, ContDiff ℝ ⊤ f →
        F (ST w f) = (H f 0).trace) ∧
    (¬ ∃ G : (Plane → Mat) → Mat, ∀ f : Plane → ℝ, ContDiff ℝ ⊤ f →
        G (H f) = ST w f 0) := by sorry
end OMA.S_mo_235774
