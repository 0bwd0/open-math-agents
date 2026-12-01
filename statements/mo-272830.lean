import Mathlib
/-! # Is the exp map for the Lie group of positive functions on a manifold a global diffeo?
https://mathoverflow.net/questions/272830

We use smooth currents, with convenient smoothness: a curve of smooth functions
is smooth when its adjoint on the product with the source manifold is smooth.
-/
open scoped Manifold ContDiff
namespace OMA.S_mo_272830
abbrev Curr {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :=
  ContMDiffMap I 𝓘(ℝ) M ℝ ∞
abbrev Pos {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :=
  {f : Curr I M // ∀ x, 0 < f x}
theorem main : ∀ {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [Nonempty M],
    ∃ e : Curr I M ≃ Pos I M,
      (∀ f x, (e f).val x = Real.exp (f x)) ∧
      (∀ g x, e.symm g x = Real.log (g.val x)) ∧
      (∀ c : ℝ → Curr I M,
        ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => c p.1 p.2) →
        ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => (e (c p.1)).val p.2)) ∧
      (∀ c : ℝ → Pos I M,
        ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => (c p.1).val p.2) →
        ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => e.symm (c p.1) p.2)) := by sorry
end OMA.S_mo_272830
