import Mathlib
/-! # Values attained by the coheight of powers of the nonunits
https://mathoverflow.net/questions/267977 -/
namespace OMA.S_mo_267977
open scoped Pointwise
variable (H : Type*) [CommMonoid H]
def M : Set H := {x | ¬ IsUnit x}
def PrimeSet (p : Set H) : Prop :=
  1 ∉ p ∧ (∀ x ∈ p, ∀ y, x*y ∈ p) ∧
    (∀ x y, x*y ∈ p → x ∈ p ∨ y ∈ p)
noncomputable def mu (k : ℕ) : ℕ∞ :=
  sSup {z | ∃ n : ℕ, z = n ∧ 0 < n ∧
    ∃ p : ℕ → Set H, p 0 = M H ^ k ∧
      ∀ i < n, PrimeSet H (p (i+1)) ∧ p i ⊂ p (i+1)}
theorem main :
    (∀ k : ℕ, 0 < k → mu H k = (if k = 1 ∨ M H ^ 2 = M H then 0 else 1)) ∧
      mu ℕ 1 = 0 ∧ mu ℕ 2 = 1 := by sorry
end OMA.S_mo_267977
