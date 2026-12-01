import Mathlib
/-! # Extending effective Cartier divisors
https://mathoverflow.net/questions/420634

Coordinate counterexample: X = P¹ × A² over ℂ, with homogeneous coordinates
[x:y] and base coordinates (v,t). Take D₁ = {t=0}, D₂ = {v=0}, and
C = {[0:1]} × {t=0}. These are integral and smooth, as is D₁ ∩ D₂.
Every effective Cartier divisor on X is cut out by a binary form of some
fixed degree n with coefficients in ℂ[v,t]: equivalently take its cone on
(A² minus the origin) × A² and close it in factorial affine four-space,
where its homogeneous height-one components have homogeneous equations.
The last condition excludes D₁ as a component; the intersection is nonempty
by containment of C. The statement is the proposed existence in this example.
-/
namespace OMA.S_mo_420634
open Polynomial
abbrev Coef := Polynomial (Polynomial ℂ)
noncomputable def form (n : ℕ) (a : ℕ → Coef) (v t x y : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (n+1), ((a i).eval (C t)).eval v * x^i * y^(n-i)

theorem main : ∃ (n : ℕ) (a : ℕ → Coef),
    (∀ v : ℂ, form n a v 0 0 1 = 0) ∧
    (∀ t : ℂ, t ≠ 0 → ∀ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) → form n a 0 t x y ≠ 0) ∧
    (∃ v x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ form n a v 0 x y ≠ 0) := by sorry
end OMA.S_mo_420634
