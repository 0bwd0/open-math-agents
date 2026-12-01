import Mathlib

/-! # Index and weight of the Weierstrass sigma function versus Zagier's note
https://mathoverflow.net/questions/386211

We use the defining expansion as a germ at zero, since the logarithmic series need not converge on the whole plane. The coefficient hypotheses are the transformation properties of the normalized Eisenstein series used in the question. The conclusion compares the modular Jacobi factors for sigma and its meromorphic reciprocal (away from its poles).
-/
namespace OMA.S_mo_386211
open scoped UpperHalfPlane MatrixGroups Topology

noncomputable def w (z : ℂ) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * z

def degree (n : ℕ) := 4 + 2*n

noncomputable def term (G : ℕ → ℍ → ℂ) (τ : ℍ) (z : ℂ) (n : ℕ) : ℂ :=
  2 * G (degree n) τ * w z ^ degree n / ((degree n).factorial : ℂ)

noncomputable def factor (k : ℤ) (m : ℚ) (g : SL(2,ℤ)) (τ : ℍ) (z : ℂ) : ℂ :=
  let D := UpperHalfPlane.denom g τ
  D ^ k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (g 1 0 : ℤ) * z^2 / D)

theorem main : ∀ (G : ℕ → ℍ → ℂ) (σ : ℍ → ℂ → ℂ),
  (∀ τ, Differentiable ℂ (σ τ)) →
  (∀ τ, ∀ᶠ z in 𝓝 (0 : ℂ), Summable (term G τ z) ∧
    σ τ z = w z / Complex.exp (G 2 τ * w z ^ 2 + ∑' n, term G τ z n)) →
  (∀ (g : SL(2,ℤ)) (τ : ℍ), let D := UpperHalfPlane.denom g τ
    G 2 (g • τ) = D^2 * G 2 τ + Complex.I * (g 1 0 : ℤ) * D / (4 * (Real.pi : ℂ))) →
  (∀ (g : SL(2,ℤ)) (τ : ℍ) n, G (degree n) (g • τ) = UpperHalfPlane.denom g τ ^ degree n * G (degree n) τ) →
  ∀ (g : SL(2,ℤ)) (τ : ℍ) (z : ℂ), let D := UpperHalfPlane.denom g τ
    σ (g • τ) (z/D) = factor (-1) (1/2) g τ z * σ τ z ∧
    (σ τ z ≠ 0 → (σ (g • τ) (z/D))⁻¹ = factor 1 (-1/2) g τ z * (σ τ z)⁻¹) := by sorry
end OMA.S_mo_386211
