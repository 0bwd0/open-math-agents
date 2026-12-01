import Mathlib
/-! # Concavity of a function implicitly defined by a polynomial
https://mathoverflow.net/questions/249566

A sufficient condition: the nonnegative matrix factors as Aᵢⱼ = uᵢ vⱼ with u nonzero and every vⱼ positive. On the positive orthant there exists a positive solution and every positive solution map has log-concave components (hence convex upper level sets).
-/
namespace OMA.S_mo_249566
abbrev V (n : ℕ) := Fin n → ℝ
def D (n : ℕ) : Set (V n) := {x | ∀ j, 0 < x j}
def Sol {n : ℕ} (A : Fin n → Fin n → ℝ) (f : V n → V n) := ∀ x ∈ D n, ∀ j, 0 < f x j ∧ (f x j)^2 = (x j)^2 * ∑ i, A i j * f x i
theorem main : ∀ (n : ℕ) (_ : 0 < n) (A : Fin n → Fin n → ℝ) (u v : V n), (∀ i, 0 ≤ u i) → (∃ i, 0 < u i) → (∀ j, 0 < v j) → (∀ i j, A i j = u i * v j) → (∃ f, Sol A f) ∧ ∀ f, Sol A f → ∀ j, ConcaveOn ℝ (D n) (fun x => Real.log (f x j)) := by sorry
end OMA.S_mo_249566
