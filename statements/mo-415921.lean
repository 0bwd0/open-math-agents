import Mathlib

/-!
# A flat polynomial with a large factor coefficient

The question displays a degree-13 flat polynomial in three forms. We verify
its expanded form and its factorization by a polynomial with coefficient 16.

Source: https://mathoverflow.net/questions/415921
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_415921

open Polynomial

theorem main :
    let x : ℤ[X] := X
    let p := (x+1)*(x^2-1)*(x^4-1)*(x^6-1)
    p = x^13+x^12-x^11-x^10-x^9-x^8+x^5+x^4+x^3+x^2-x-1 ∧
    p = (x-1)^3*(x^10+4*x^9+8*x^8+12*x^7+15*x^6+16*x^5+
      15*x^4+12*x^3+8*x^2+4*x+1) := by sorry

end OMA.S_mo_415921