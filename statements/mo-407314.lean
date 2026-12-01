import Mathlib
/-! # Transitive Lie group actions with uniformly bounded derivatives
https://mathoverflow.net/questions/407314

The second clause uses the orientation-preserving affine group of the line in coordinates
(a,b), acting by x ↦ exp(a) * x + b.
-/
namespace OMA.S_mo_407314
open scoped Manifold ContDiff
structure VNorm (E : Type*) [AddCommGroup E] [Module ℝ E] extends Seminorm ℝ E where
  definite : ∀ v, toSeminorm v = 0 → v = 0

noncomputable def push {E H M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [SMul G M] (g : G) (x : M) := mfderiv I I (fun y : M => g • y) x

theorem main :
    (∀ (F K G E H M : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [TopologicalSpace K] (J : ModelWithCorners ℝ F K) [Group G] [TopologicalSpace G]
      [ChartedSpace K G] [LieGroup J ∞ G] [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MulAction G M]
      [MulAction.IsPretransitive G M], ContMDiff (J.prod I) I ∞ (fun p : G × M => p.1 • p.2) →
      ((∃ (p : (x : M) → VNorm (TangentSpace I x)) (C : ℝ), 0 < C ∧ ∀ (g : G) x v,
        (p (g • x)).toSeminorm (push I g x v) ≤ C * (p x).toSeminorm v) ↔
       ∃ (p : (x : M) → VNorm (TangentSpace I x)), ∀ (g : G) x v,
        (p (g • x)).toSeminorm (push I g x v) = (p x).toSeminorm v)) ∧
    ¬ ∃ (p : ℝ → VNorm ℝ) (C : ℝ), 0 < C ∧ ∀ (a b x v : ℝ),
      (p (Real.exp a * x + b)).toSeminorm (fderiv ℝ (fun y : ℝ => Real.exp a * y + b) x v) ≤
        C * (p x).toSeminorm v := by sorry
end OMA.S_mo_407314
