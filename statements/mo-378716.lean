import Mathlib

/-! # A contradiction caused by the Kähler identity and the formal adjoint relation
https://mathoverflow.net/questions/378716

Operator form of the argument on bundle-valued forms. The curvature normalization
is an extra hypothesis, not an identity on ordinary scalar forms. Harmonicity is
expressed by closedness and coclosedness for the Dolbeault operator. The last
hypothesis is the Lefschetz grading relation on a form of total degree k in
complex dimension n. We pair against the second (linear) slot in Lean.
-/
namespace OMA.S_mo_378716

theorem main : ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (L Λ D B Da Ba Θ : V →ₗ[ℂ] V) (n k : ℕ) (η : V),
    (∀ x y, inner ℂ y (L x) = inner ℂ (Λ y) x) →
    (∀ x y, inner ℂ y (D x) = inner ℂ (Da y) x) →
    (∀ x y, inner ℂ y (B x) = inner ℂ (Ba y) x) →
    (∀ x, L x = (Complex.I / (2 * (Real.pi : ℂ))) • Θ x) →
    (∀ x, Θ x = D (B x) + B (D x)) →
    (∀ x, Λ (B x) - B (Λ x) = (-Complex.I) • Da x) →
    B η = 0 → Ba η = 0 →
    L (Λ η) - Λ (L η) = ((k : ℂ) - (n : ℂ)) • η →
    Λ η = 0 ∧ Da η = 0 ∧ (n < k → η = 0) := by sorry
end OMA.S_mo_378716
