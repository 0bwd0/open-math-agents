import Mathlib
/-! # How many compatible linear orders exist on the classical Laver tables?
https://mathoverflow.net/questions/284241

In the paired numbering, `(i,false)` and `(i,true)` denote `2*i+1` and
`2*i+2`. A permutation to the standard ranks specifies a linear order.
-/
namespace OMA.S_mo_284241
abbrev A (k : ℕ) := Fin k × Bool
def next {k : ℕ} [NeZero k] : A k → A k
  | (i,false) => (i,true)
  | (i,true) => (i+1,false)
def Good {k : ℕ} (f : A k → A k → A k) (p : A k ≃ Fin (k*2)) : Prop :=
  ∀ x y z, p y ≤ p z → p (f x y) ≤ p (f x z)
theorem main : ∀ (n : ℕ) (k : ℕ) [NeZero k], k = 2^(n+1) →
    ∀ f : A k → A k → A k, (∀ x, f x (0,false) = next x) →
    (∀ x y z, f x (f y z) = f (f x y) (f x z)) →
    Nat.card {p : A k ≃ Fin (k*2) // Good f p} * 2^(k-1) ≤ (k*2).factorial := by sorry
end OMA.S_mo_284241
