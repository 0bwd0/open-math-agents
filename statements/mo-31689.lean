import Mathlib
/-! # Ideals weak equivalence and "finite" equivalence
https://mathoverflow.net/questions/31689

Use integral representatives of fractional ideals (clear denominators).
`L/d` is an invertible fractional ideal precisely when `L*M=(c)` for some integral ideal `M` and nonzero `c` (its inverse is then `d*M/c`).
-/
namespace OMA.S_mo_31689
open scoped Pointwise
abbrev Red {R : Type*} [CommRing R] (I : Ideal R) (a : R) :=
  I ⧸ (a • (⊤ : Submodule R I))
def MultipliesTo {R : Type*} [CommRing R] (I J : Ideal R) : Prop :=
  ∃ (d : R) (_ : d ≠ 0) (L : Ideal R), I * L = Ideal.span {d} * J ∧
    ∃ (M : Ideal R) (c : R), c ≠ 0 ∧ L*M = Ideal.span {c}

theorem main : ∀ (K : Type) [Field K] [NumberField K] (R : Subalgebra ℤ K),
    Module.Finite ℤ R → IsFractionRing R K → ∀ I J : Ideal R, I ≠ ⊥ → J ≠ ⊥ →
    (∀ a : R, a ≠ 0 → Nonempty (Red I a ≃ₗ[R] Red J a)) →
    MultipliesTo I J ∧ MultipliesTo J I := by sorry
end OMA.S_mo_31689
