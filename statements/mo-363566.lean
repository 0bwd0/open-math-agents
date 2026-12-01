import Mathlib

/-! # Conv A = Dual B
https://mathoverflow.net/questions/363566
-/
namespace OMA.S_mo_363566

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def ConeSet {n : ℕ} (A : Set (E n)) : Prop :=
  0 ∈ A ∧ ∀ x ∈ A, ∀ t : ℝ, 0 ≤ t → t • x ∈ A

def dual {n : ℕ} (A : Set (E n)) : Set (E n) :=
  {y | ∀ x ∈ A, 0 ≤ inner ℝ x y}

theorem main : ∀ (n : ℕ), 0 < n → ∀ A B : Set (E n), ConeSet A → ConeSet B →
    (∀ a ∈ A, ∀ b ∈ B, 0 ≤ inner ℝ a b) →
    (convexHull ℝ A = dual B ↔ IsClosed (convexHull ℝ A) ∧
      dual A ⊆ closure (convexHull ℝ B)) := by sorry

end OMA.S_mo_363566
