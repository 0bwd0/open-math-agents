import Mathlib
/-! # Extension of hyperderivatives
https://mathoverflow.net/questions/401265

The Laurent variable is `1/T`. On a finite extension we use its finite-dimensional K-vector-space topology.
-/
namespace OMA.S_mo_401265
open scoped BigOperators IntermediateField
abbrev K (k : Type) [Field k] := LaurentSeries k
def binomZ (n : ℤ) (h : ℕ) : ℤ := (∏ j ∈ Finset.range h, (n - j)) / (h.factorial : ℤ)
theorem main : ∀ (k : Type) [Field k] [Fintype k] (a : AlgebraicClosure (K k)),
  let L := (IntermediateField.adjoin (K k) {a} : IntermediateField (K k) _)
  ∃ D : ℕ → L → L,
    D 0 = id ∧ (∀ h, @Continuous L L (moduleTopology (K k) L) (moduleTopology (K k) L) (D h)) ∧
    (∀ h x y, D h (x+y) = D h x + D h y) ∧
    (∀ h x y, D h (x*y) = ∑ j ∈ Finset.range (h+1), D j x * D (h-j) y) ∧
    (∀ h (x : K k), ∃ y : K k, D h (algebraMap (K k) L x) = algebraMap (K k) L y ∧
      ∀ i : ℤ, y.coeff (i+h) = (binomZ (-i) h : k) * x.coeff i) := by sorry
end OMA.S_mo_401265
