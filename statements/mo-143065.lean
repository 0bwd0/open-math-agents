import Mathlib

/-!
# Comparing different Euclidean algorithms on a Euclidean domain
[Source](https://mathoverflow.net/questions/143065)

We formalize the second question of the post ("Question for starters"):
for a fixed Euclidean norm `ν` on an integral domain `R` (even assumed
multiplicative), does taking a minimal-norm remainder at each division step
always achieve the minimal number of steps in the Euclidean algorithm?
-/

namespace OMA.S_mo_143065

/-- A multiplicative Euclidean norm on a commutative integral domain `R`. -/
structure IsEuclideanNorm (R : Type) [CommRing R] [IsDomain R] (ν : R → ℕ) : Prop where
  map_zero : ν 0 = 0
  zero_iff : ∀ x, ν x = 0 ↔ x = 0
  map_mul : ∀ x y, ν (x * y) = ν x * ν y
  div_rem : ∀ a b, b ≠ 0 → ∃ q r, a = q * b + r ∧ ν r < ν b

/-- `EuclidSteps ν a b n` holds if there is a valid `n`-step Euclidean algorithm
starting from `(a, b)` with respect to `ν`, terminating when the remainder is `0`. -/
inductive EuclidSteps {R : Type} [CommRing R] (ν : R → ℕ) : R → R → ℕ → Prop
  | zero (a : R) : EuclidSteps ν a 0 0
  | step (a b q r : R) (n : ℕ) :
      b ≠ 0 → a = q * b + r → ν r < ν b →
      EuclidSteps ν b r n → EuclidSteps ν a b (n + 1)

/-- `MinRemSteps ν a b n` holds if there is an `n`-step minimal-remainder Euclidean
algorithm starting from `(a, b)` with respect to `ν`, where each remainder minimizes `ν`. -/
inductive MinRemSteps {R : Type} [CommRing R] (ν : R → ℕ) : R → R → ℕ → Prop
  | zero (a : R) : MinRemSteps ν a 0 0
  | step (a b q r : R) (n : ℕ) :
      b ≠ 0 → a = q * b + r → ν r < ν b →
      (∀ q' r', a = q' * b + r' → ν r ≤ ν r') →
      MinRemSteps ν b r n → MinRemSteps ν a b (n + 1)

theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R] (ν : R → ℕ),
      IsEuclideanNorm R ν →
      ∀ (a b : R) (n : ℕ),
        a ≠ 0 → b ≠ 0 → ν b < ν a →
        EuclidSteps ν a b n →
        ∃ m, m ≤ n ∧ MinRemSteps ν a b m := by
  sorry

end OMA.S_mo_143065
