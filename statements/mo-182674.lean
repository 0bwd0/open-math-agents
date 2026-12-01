import Mathlib
/-! # The construction of the 257gon
https://mathoverflow.net/questions/182674

At a split with child multiplicity m, use the multiplier t of order 2m. The constant coefficient is half a sum of parent periods, indexed by the odd powers r of t and evaluated at exponent x(1+r). Thus repeated parent cosets contribute their multiplicities (cyclotomic numbers).
-/
namespace OMA.S_mo_182674
abbrev F := ZMod 257
noncomputable def period (ζ : ℂ) (x t : F) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range n, ζ ^ (x * t^j).val

theorem main : ∀ ζ : ℂ, IsPrimitiveRoot ζ 257 → ∀ k : Fin 8, ∀ x : F,
    let m := 2 ^ (7-k.val)
    let t : F := 3 ^ (2^k.val)
    let A := period ζ x (t^2) m
    let B := period ζ (x*t) (t^2) m
    let P := period ζ x t (2*m)
    let C := (∑ i ∈ Finset.range m, period ζ (x*(1+t^(2*i+1))) t (2*m)) / 2
    A+B = P ∧ A*B = C ∧ (∀ z : ℂ, (z-A)*(z-B) = z^2-P*z+C) := by sorry
end OMA.S_mo_182674
