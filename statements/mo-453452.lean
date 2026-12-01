import Mathlib

/-! # How do you ensure that the product of two power series is equidistributed?
https://mathoverflow.net/questions/453452

A sufficient condition in characteristic two: take the alternating series with
ones in even degrees as the second factor. In the first factor require equal
coefficients in successive aligned pairs, except for a complementary initial pair.
-/
namespace OMA.S_mo_453452
open Filter PowerSeries

def Equidist (p : ℕ) [NeZero p] (f : PowerSeries (ZMod p)) : Prop :=
  ∀ a : ZMod p, Tendsto (fun N : ℕ =>
    (((Finset.range N).filter (fun n => coeff n f = a)).card : ℝ) / N)
    atTop (nhds (1 / (p : ℝ)))

theorem main : ∀ f g : PowerSeries (ZMod 2), Equidist 2 f → Equidist 2 g →
    (1 - X ^ 2) * g = 1 → coeff 0 f ≠ coeff 1 f →
    (∀ k : ℕ, 0 < k → coeff (2*k) f = coeff (2*k+1) f) →
    Equidist 2 (f * g) := by sorry
end OMA.S_mo_453452
