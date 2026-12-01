import Mathlib
/-! # Detecting symmetries in polynomials that lead to nice geometric properties
https://mathoverflow.net/questions/436138

Even the full affine symmetry group does not determine whether every local minimum is global.
-/
namespace OMA.S_mo_436138
abbrev V (n : ℕ) := Fin (n+1) → ℝ
noncomputable def valP {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℝ) (x : V n) : ℝ := MvPolynomial.eval x p
def Good {n : ℕ} (f : V n → ℝ) : Prop := ∀ x, IsLocalMin f x → ∀ y, f x ≤ f y
theorem main : ∀ n : ℕ, ∃ p q : MvPolynomial (Fin (n+1)) ℝ,
    Good (valP p) ∧ ¬ Good (valP q) ∧
    (∀ A : V n ≃ᵃ[ℝ] V n, (∀ x, valP p (A x) = valP p x) ↔ (∀ x, valP q (A x) = valP q x)) := by sorry
end OMA.S_mo_436138
