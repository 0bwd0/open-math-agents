import Mathlib

/-!
# MO 225781: finitely many quadratic recipes for the zeros of an isotropic ternary form

Source: https://mathoverflow.net/questions/225781
Credit: @mjkang-estrella

The question. For integers `B > A > 0` consider the ternary form
`A (x^2 + y^2 + z^2) - B (y z + z x + x y)`. A recipe is an integer `3 x 3` matrix `R`; it
produces the vector `R U` where `U = (u^2, u v, v^2)` for integers `u`, `v`. The question asks
whether all primitive integer solutions (those with `gcd(x, y, z) = 1`) can be parametrized by a
finite number of recipes `R_1, ..., R_k`, that is, whether every primitive solution is of the
form `R_j U` for some `j` and some coprime pair `(u, v)`. The asker conjectures that this always
works out with finitely many recipes when `gcd(A, B) = 1` (the post writes `gcd(A,B)=0`, a
typo), `B > A > 0`, and both `B - A` and `B + 2 A` are of the form `s^2 + 3 t^2` (the asker's
criterion for the form to have a nonzero integer zero).

Answer formalized here: yes, and in fact the hypotheses on `gcd(A, B)` and on `s^2 + 3 t^2` are
not needed, although they are kept below so that the statement is exactly the conjecture.

Already answered on MathOverflow: no; the only answers give further worked examples and a
three-parameter formula, not a proof of the finiteness claim.

Translation choices.
* Vectors in `Z^3` are functions `Fin 3 -> Z`; `form A B X` is the quadratic form above.
* `quadVec u v` is the column vector `(u^2, u v, v^2)` called `U` in the question, and a recipe
  `R` produces `Matrix.mulVec R (quadVec u v)`, which is `R U`.
* Each recipe is required to produce solutions for all integers `u`, `v`. Recipes are not
  required to produce only primitive solutions: as in the question, outputs with a common factor
  are simply discarded. The finite family is a `Finset` of integer matrices.
* `IsPrimitive X` says that the only natural number dividing all three entries of `X` is `1`,
  i.e. `gcd(x, y, z) = 1`. Every primitive solution must equal `R U` for some recipe `R` in the
  family and some `u`, `v` with `gcd(u, v) = 1`; the sign of a solution is not normalized, so
  both `X` and `-X` must be covered.
* In the worked examples the asker also notices that the recipes can be chosen with a special
  cyclic pattern and with `u, v >= 0` after sorting the coordinates; those are observations
  about the examples, not part of the finiteness question, and are not required here.
-/

namespace OMA.S_mo_225781

/-- The ternary quadratic form `A (x^2 + y^2 + z^2) - B (y z + z x + x y)`. -/
def form (A B : ℤ) (X : Fin 3 → ℤ) : ℤ :=
  A * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) - B * (X 1 * X 2 + X 2 * X 0 + X 0 * X 1)

/-- The column vector `U = (u^2, u v, v^2)`. -/
def quadVec (u v : ℤ) : Fin 3 → ℤ := ![u ^ 2, u * v, v ^ 2]

/-- `gcd(x, y, z) = 1`. -/
def IsPrimitive (X : Fin 3 → ℤ) : Prop :=
  ∀ d : ℕ, (d : ℤ) ∣ X 0 → (d : ℤ) ∣ X 1 → (d : ℤ) ∣ X 2 → d = 1

/-- Finitely many recipes `R_j U` parametrize all primitive integer solutions. -/
theorem main : ∀ A B : ℤ, 0 < A → A < B → Int.gcd A B = 1 →
    (∃ s t : ℤ, B - A = s ^ 2 + 3 * t ^ 2) → (∃ s t : ℤ, B + 2 * A = s ^ 2 + 3 * t ^ 2) →
    ∃ Rs : Finset (Matrix (Fin 3) (Fin 3) ℤ),
      (∀ R ∈ Rs, ∀ u v : ℤ, form A B (Matrix.mulVec R (quadVec u v)) = 0) ∧
      ∀ X : Fin 3 → ℤ, form A B X = 0 → IsPrimitive X →
        ∃ R ∈ Rs, ∃ u v : ℤ, Int.gcd u v = 1 ∧ Matrix.mulVec R (quadVec u v) = X := by
  sorry

end OMA.S_mo_225781
