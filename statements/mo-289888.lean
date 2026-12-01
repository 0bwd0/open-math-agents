import Mathlib

/-! # Distance measures that preserve Pythagoras' theorem but break the triangle inequality
https://mathoverflow.net/questions/289888

An algebraic supporting-functional construction of divergences, with a nonmetric instance.
-/
namespace OMA.S_mo_289888

def Supports {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Set V)
    (F : V → ℝ) (L : V → V →ₗ[ℝ] ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → F y + L y (x-y) < F x

noncomputable def divergence {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : V → ℝ) (L : V → V →ₗ[ℝ] ℝ) (x y : V) : ℝ := F x - F y - L y (x-y)

theorem main : (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (S : Set V)
    (F : V → ℝ) (L : V → V →ₗ[ℝ] ℝ), Supports S F L →
    let D := divergence F L
    (∀ x ∈ S, D x x = 0) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 0 < D x y) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, D x z = D x y + D y z ↔ (L y - L z) (x-y) = 0)) ∧
    (∃ (S : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ) (L : ℝ × ℝ → (ℝ × ℝ →ₗ[ℝ] ℝ)),
      Supports S F L ∧
      let D := divergence F L
      (∃ x ∈ S, ∃ y ∈ S, D x y ≠ D y x) ∧
      (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, D x y + D y z < D x z ∧
        Real.sqrt (D x y) + Real.sqrt (D y z) < Real.sqrt (D x z)) ∧
      (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
        D x y + D y z = D x z)) := by sorry

end OMA.S_mo_289888
