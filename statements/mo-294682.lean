import Mathlib
/-! # Norm function is proper on subsets of positive line bundle
https://mathoverflow.net/questions/294682

We use the underlying topological statement: the dual Hermitian line admits local
unit frames, so each vector over a frame domain is a scalar times the frame,
of norm the modulus of the scalar. Zariski closed implies analytically closed.
Neither positivity nor avoidance of the zero section is needed.
-/
namespace OMA.S_mo_294682
open Set
theorem main : ∀ {X V : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace V] (π : V → X) (n : V → ℝ), Continuous n →
    (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ φ : U × ℂ → V, Continuous φ ∧
        (∀ p, π (φ p) = p.1.val ∧ n (φ p) = ‖p.2‖) ∧
        (∀ v, π v ∈ U → ∃ p, φ p = v)) →
    ∀ S : Set V, IsClosed S → IsProperMap (fun v : S => n v.val ^ 2) := by sorry
end OMA.S_mo_294682
