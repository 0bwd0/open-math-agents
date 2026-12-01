import Mathlib

namespace OMA.S_mo_462624

abbrev V (n : ℕ) := ℝ × (Fin n → ℝ) × (Fin n → ℝ)

def omega {n : ℕ} (u v : V n) : ℝ :=
  -(∑ i, u.2.1 i * v.2.2 i) + ∑ i, u.2.2 i * v.2.1 i

def act {n : ℕ} (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (u : V n) : V n :=
  (u.1, fun i => a i * u.1 + u.2.1 i + ∑ j, B i j * u.2.2 j, u.2.2)

theorem main : ∀ (n : ℕ), 0 < n → ∀ (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
  (∀ u v, omega (act a B u) (act a B v) = omega u v) ↔
  (∀ i, a i = 0) ∧ (∀ i j, B i j = B j i) := by sorry

end OMA.S_mo_462624
