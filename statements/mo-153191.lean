import Mathlib
/-! # Suprema and infima in spaces ordered by non-normal cones
https://mathoverflow.net/questions/153191 -/
namespace OMA.S_mo_153191
open Filter Set Topology
abbrev B := BoundedContinuousFunction ℕ ℝ
abbrev V := B × B × B
def leC (C : Set V) (x y : V) := y - x ∈ C
theorem main : ∃ C : Set V, IsClosed C ∧ (interior C).Nonempty ∧ (0 : V) ∈ C ∧
    (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) ∧ (∀ r : ℝ, 0 ≤ r → ∀ x ∈ C, r • x ∈ C) ∧
    (∀ x ∈ C, -x ∈ C → x = 0) ∧
    (¬ ∃ K : ℝ, 1 ≤ K ∧ ∀ x y : V, leC C 0 x → leC C x y → ‖x‖ ≤ K * ‖y‖) ∧
    ∃ x l u : ℕ → V, Tendsto x atTop (𝓝 0) ∧
      (∀ n, (∀ m ≥ n, leC C (l n) (x m)) ∧
        (∀ z, (∀ m ≥ n, leC C z (x m)) → leC C z (l n)) ∧
        (∀ m ≥ n, leC C (x m) (u n)) ∧
        (∀ z, (∀ m ≥ n, leC C (x m) z) → leC C (u n) z)) ∧
      ¬ (Tendsto l atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 0)) := by sorry
end OMA.S_mo_153191
