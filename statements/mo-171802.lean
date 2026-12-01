import Mathlib

/-! # Denseness of finite rank operators in B(X,Y)
https://mathoverflow.net/questions/171802

A sufficient condition with no separability restriction on the domain is a separable target with the bounded approximation property (in its finite-test-set formulation).
-/
namespace OMA.S_mo_171802
open Filter Topology

def BAP (𝕜 Y : Type*) [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset Y) (ε : ℝ), 0 < ε →
    ∃ P : Y →L[𝕜] Y, FiniteDimensional 𝕜 (LinearMap.range P.toLinearMap) ∧
      ‖P‖ ≤ C ∧ ∀ y ∈ s, dist (P y) y < ε

theorem main : ∀ (𝕜 X Y : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace Y], BAP 𝕜 Y → ∀ T : X →L[𝕜] Y,
    ∃ (F : ℕ → X →L[𝕜] Y) (M : ℝ), (∀ n, FiniteDimensional 𝕜 (LinearMap.range (F n).toLinearMap)) ∧
      (∀ n, ‖F n‖ ≤ M) ∧ ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (T x)) := by sorry
end OMA.S_mo_171802
