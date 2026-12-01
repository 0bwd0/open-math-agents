import Mathlib
/-! # From fractional matching to integral matching in tripartite hypergraphs
https://mathoverflow.net/questions/365064 -/
namespace OMA.S_mo_365064

theorem main : ∀ (n m : ℕ), 1 ≤ n → 2*n-1 ≤ m →
  ∀ (E : Fin n → Fin n → Fin m → Prop) (w : Fin n → Fin n → Fin m → ℝ),
  (∀ x y z, 0 ≤ w x y z) → (∀ x y z, ¬ E x y z → w x y z = 0) →
  (∀ x, ∑ y, ∑ z, w x y z = 1) → (∀ y, ∑ x, ∑ z, w x y z = 1) →
  (∀ z, ∑ x, ∑ y, w x y z = (n : ℝ)/(2*n-1)) →
  ∃ (f : Fin n → Fin n) (g : Fin n → Fin m), Function.Injective f ∧ Function.Injective g ∧
    ∀ x, E x (f x) (g x) := by sorry
end OMA.S_mo_365064
