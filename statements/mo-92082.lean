import Mathlib
/-! # Faces of a polytope
Source: https://mathoverflow.net/questions/92082 -/
namespace OMA.S_mo_92082
abbrev V (m : ℕ) := Fin m → ℝ
def region {n m : ℕ} (a : Fin n → V m) (b : Fin n → ℝ) : Set (V m) := {x | ∀ i, dotProduct (a i) x ≤ b i}
def slice {n m : ℕ} (a : Fin n → V m) (b : Fin n → ℝ) (I : Finset (Fin n)) : Set (V m) := {x | x ∈ region a b ∧ ∀ i ∈ I, dotProduct (a i) x = b i}
def Face {m : ℕ} (P F : Set (V m)) := Convex ℝ F ∧ IsExtreme ℝ P F

theorem main : ∀ (n m k : ℕ), m < n → k < m → (a : Fin n → V m) →
    (∀ u : V m, u ≠ 0 → ∀ c : ℝ, (Finset.univ.filter (fun i => dotProduct u (a i) = c)).card ≤ m) →
    Bornology.IsBounded (region a (fun i => if i.val < k then 0 else 1)) →
    let b : Fin n → ℝ := fun i => if i.val < k then 0 else 1
    let P := region a b
    let D := region a (fun _ => 1)
    (∀ F, Face P F ↔ F = ∅ ∨ ∃ I, F = slice a b I) ∧ (Face D P ↔ P = D) := by sorry
end OMA.S_mo_92082
