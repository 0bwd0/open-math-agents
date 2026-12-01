import Mathlib

/-! # Automorphisms of a matrix in Smith normal form?
https://mathoverflow.net/questions/75127
-/
namespace OMA.S_mo_75127

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

/-- First components of the four proposed types, allowing their inverses. -/
def Letter {n : ℕ} (d : Fin n → ℤ) (A : Mat n) : Prop :=
  (∃ i j, i < j ∧ d i = d j ∧ A = fun k l => if Equiv.swap i j k = l then 1 else 0) ∨
  (∃ i : Fin n, A = fun k l => if k = l then (if k = i then -1 else 1) else 0) ∨
  (∃ i j : Fin n, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (i < j ∨ j < i) ∧
    A = fun k l => (if k = l then 1 else 0) +
      (if k = i ∧ l = j then s * (if i < j then 1 else d i / d j) else 0))

/-- Projection to the first component determines the second uniquely for nonsingular D. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ (d : Fin n → ℤ),
    (∀ i, 0 < d i) → (∀ i j, i < j → d i ∣ d j) →
    ∀ P Q : Mat n, IsUnit P.det → IsUnit Q.det →
    P * Matrix.diagonal d * Q = Matrix.diagonal d →
    ∃ w : List (Mat n), (∀ A ∈ w, Letter d A) ∧ w.prod = P := by sorry

end OMA.S_mo_75127
