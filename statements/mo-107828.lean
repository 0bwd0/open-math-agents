import Mathlib
/-! # Elements whose conjugates are of the same absolute value in cyclotomic fields
https://mathoverflow.net/questions/107828

Use polynomial coordinates z=f(ζ) (every element of a simple algebraic extension has such coordinates). The conjugates are indexed by all primitive p-th roots instead of by powers of a chosen Galois generator. The tests below involve only rational polynomial arithmetic on the coordinates.
-/
namespace OMA.S_mo_107828
open Polynomial
noncomputable def productPoly (p : ℕ) (f : ℚ[X]) : ℚ[X] := f * f.comp (X^(p-1))
theorem main : ∀ (p : ℕ) (_ : p.Prime) (ζ : ℂ) (_ : IsPrimitiveRoot ζ p) (f : ℚ[X]) (k : ℤ) (_ : Odd k),
  ((∀ w : ℂ, IsPrimitiveRoot w p → ‖aeval w f‖ = ‖aeval ζ f‖) ↔
    ∀ i < p, i.Coprime p → cyclotomic p ℚ ∣ (productPoly p f).comp (X^i) - productPoly p f) ∧
  ((∀ w : ℂ, IsPrimitiveRoot w p → ‖aeval w f‖ ^ 2 = (k : ℝ)*p+1) ↔
    cyclotomic p ℚ ∣ productPoly p f - C ((k : ℚ)*p+1)) := by sorry
end OMA.S_mo_107828
