import Mathlib
/-! # A property of an irreducible root system
https://mathoverflow.net/questions/472517

Use simple-root lattice coordinates, with the positive definite inner product scaled to an integral Gram matrix. -/
namespace OMA.S_mo_472517
abbrev V (n : ℕ) := Fin n → ℤ
def e {n : ℕ} (i : Fin n) : V n := fun j => if j = i then 1 else 0
def dot {n : ℕ} (g : Fin n → Fin n → ℤ) (x y : V n) : ℤ := ∑ i, ∑ j, x i * g i j * y j
def ht {n : ℕ} (x : V n) : ℤ := ∑ i, x i
def count {n : ℕ} (s : Finset (V n)) (k : Fin n) (m : ℤ) := (s.filter fun x => (∀ i, e k i ≤ x i) ∧ (∃ i, e k i < x i) ∧ ht x = m).card
 theorem main : ∀ (n : ℕ) (g : Fin n → Fin n → ℤ) (s : Finset (V n)),
 (∀ i j, g i j = g j i) → (∀ x : V n, x ≠ 0 → 0 < dot g x x) →
 (∀ i, e i ∈ s) → (0 : V n) ∉ s → (∀ x ∈ s, ((∀ i, 0 ≤ x i) ∨ (∀ i, x i ≤ 0))) →
 (∀ x ∈ s, ∀ y ∈ s, ∃ t : ℤ, t * dot g x x = 2 * dot g x y ∧ (y - t • x) ∈ s) →
 (∀ x ∈ s, ∀ t : ℤ, t • x ∈ s → t = 1 ∨ t = -1) →
 (∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → ∃ i ∈ A, ∃ j ∉ A, g i j ≠ 0) →
 ∀ (top : V n), top ∈ s → (∀ x ∈ s, ∀ i, x i ≤ top i) → ∀ k (m : ℤ), 0 < m → m < ht top → count s k m = count s k ((ht top + 1) - m - 1) := by sorry
end OMA.S_mo_472517
