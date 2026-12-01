import Mathlib

/-!
# Null sets in PDE
Source: https://mathoverflow.net/questions/140950

For a candidate solution on the finite time interval, compare the weak equation with test-dependent exceptional sets to the dual-space equation with a common exceptional set. `du` represents the weak time derivative; its relation to `u` is not needed for this quantifier interchange. We take the standard separable test space setting.
-/
namespace OMA.S_mo_140950
open MeasureTheory

theorem main : ∀ (T : ℝ), 0 < T → ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace.SeparableSpace V] (u : ℝ → V) (du f : ℝ → (V →L[ℝ] ℝ)) (A : V → (V →L[ℝ] ℝ)),
    let μ := volume.restrict (Set.Icc 0 T)
    MemLp u 2 μ → MemLp du 2 μ →
    ((∀ v : ℝ → V, MemLp v 2 μ → ∀ᵐ t ∂μ, du t (v t) + A (u t) (v t) = f t (v t)) ↔
      ∀ᵐ t ∂μ, du t + A (u t) = f t) := by
  sorry

end OMA.S_mo_140950
