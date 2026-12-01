import Mathlib
/-! # Polyhedron coordinate bound
https://mathoverflow.net/questions/392341

There is no bound for all feasible integer points (even at fixed input), nor a dimension-only bound merely from boundedness. A sufficient condition for a uniform bound is boundedness together with a dimension-dependent finite alphabet for the rational input coefficients (including right hand sides).
-/
namespace OMA.S_mo_392341

def pts {m n : ℕ} (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ) : Set (Fin n → ℤ) :=
  {x | ∀ i, ∑ j, A i j * (x j : ℚ) ≤ b i}
def within {n : ℕ} (R : ℕ) (x : Fin n → ℤ) := ∀ j, (x j).natAbs ≤ R

theorem main :
    (∃ (A : Fin 1 → Fin 1 → ℚ) (b : Fin 1 → ℚ), ∀ R, ∃ x ∈ pts A b, ¬ within R x) ∧
    (∀ R, ∃ (A : Fin 2 → Fin 1 → ℚ) (b : Fin 2 → ℚ),
      (∃ S, ∀ x ∈ pts A b, within S x) ∧ ∃ x ∈ pts A b, ¬ within R x) ∧
    (∀ (D : ℕ → Finset ℚ) (n : ℕ), ∃ R, ∀ (m : ℕ) (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ),
      (∀ i j, A i j ∈ D n) → (∀ i, b i ∈ D n) → (∃ S, ∀ x ∈ pts A b, within S x) →
      ∀ x ∈ pts A b, within R x) := by sorry
end OMA.S_mo_392341
