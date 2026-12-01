import Mathlib

/-! # On harmonic pairs of n-sets of points
https://mathoverflow.net/questions/507875

Use nonzero homogeneous coordinate pairs for points of the Riemann sphere.
The completion vector uses only the given points, not the unknown last point.
-/
namespace OMA.S_mo_507875

abbrev V := ℂ × ℂ

def bracket (p q : V) : ℂ := p.1 * q.2 - p.2 * q.1

noncomputable def harmonic {m : ℕ} (x y : Fin m → V) : Prop :=
  (∑ σ : Equiv.Perm (Fin m), ∏ i, bracket (x (σ i)) (y i)) = 0

noncomputable def weight {n : ℕ} (x : Fin (n+1) → V) (y : Fin n → V)
    (σ : Equiv.Perm (Fin (n+1))) : ℂ := ∏ i, bracket (x (σ i.castSucc)) (y i)

noncomputable def completion {n : ℕ} (x : Fin (n+1) → V) (y : Fin n → V) : V :=
  ∑ σ : Equiv.Perm (Fin (n+1)), weight x y σ • x (σ (Fin.last n))

theorem main : ∀ (n : ℕ) (_ : 1 ≤ n) (x : Fin (n+1) → V) (y : Fin n → V),
    (∀ i, x i ≠ 0) → (∀ i, y i ≠ 0) → (∀ i, bracket (x i.castSucc) (y i) ≠ 0) →
    ∀ z : V, z ≠ 0 → bracket (x (Fin.last n)) z ≠ 0 →
    (harmonic x (Fin.lastCases z y) ↔ completion x y = 0 ∨
      ∃ t : ℂ, t ≠ 0 ∧ z = t • completion x y) := by sorry

end OMA.S_mo_507875
