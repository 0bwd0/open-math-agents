import Mathlib

/-! # Real-rooted polynomials and higher rank matrices
https://mathoverflow.net/questions/197975

On the space of polynomials of degree at most r in the pencil variable (the
bound for a rank-r perturbation), the order-r Taylor operator is translation.
We allow arbitrary additional polynomial variables, and the translation
parameter can itself be in the upper half-plane.
-/
namespace OMA.S_mo_197975
open Polynomial
abbrev Coeff (m : ℕ) := MvPolynomial (Fin m) ℝ
noncomputable def slice {m : ℕ} (P : Polynomial (Coeff m)) (w : Fin m → ℂ) : Polynomial ℂ :=
  P.map (MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) w)
noncomputable def jet {m : ℕ} (r : ℕ) (P : Polynomial (Coeff m)) (w : Fin m → ℂ) (z t : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (r+1), ((hasseDeriv k (slice P w)).eval z * t^k)
def Stable {m : ℕ} (P : Polynomial (Coeff m)) : Prop :=
  ∀ w : Fin m → ℂ, (∀ i, 0 < (w i).im) → ∀ z : ℂ, 0 < z.im → (slice P w).eval z ≠ 0

theorem main : ∀ (m r : ℕ) (P : Polynomial (Coeff m)), P.natDegree ≤ r →
    (∀ w z t, jet r P w z t = (slice P w).eval (z + t)) ∧
    (Stable P → ∀ w : Fin m → ℂ, (∀ i, 0 < (w i).im) → ∀ z t : ℂ,
      0 < z.im → 0 ≤ t.im → jet r P w z t ≠ 0) := by sorry
end OMA.S_mo_197975
