import Mathlib
/-! # Group of units of a valuation
https://mathoverflow.net/questions/250387
-/
namespace OMA.S_mo_250387
universe u
variable {K : Type u} [Field K]
def U (G : Subgroup Kˣ) (x : K) : Prop := ∃ a ∈ G, (a : K) = x
def B (G : Subgroup Kˣ) (x : K) : Prop := U G x ∨ U G (1 + x)

theorem main : ∀ (K : Type u) [Field K] (G : Subgroup Kˣ),
    (∃ (Γ : Type u) (_ : LinearOrderedCommGroupWithZero Γ) (v : Valuation K Γ),
      ∀ a : Kˣ, a ∈ G ↔ v (a : K) = 1) ↔
    (∀ x y, B G x → B G y → B G (x + y)) ∧
    (∀ x y, B G x → B G y → B G (x * y)) ∧
    (∀ x, B G x → B G x → B G (-x)) ∧
    (∀ x, B G x ∨ B G x⁻¹) ∧
    (∀ a : Kˣ, B G (a : K) → B G (a : K)⁻¹ → a ∈ G) := by sorry
end OMA.S_mo_250387
