import Mathlib
/-! # Random polynomials with a represented root in Q(α)
https://mathoverflow.net/questions/235845

Use a uniform k-bit integer seed s (k positive). Dense translated coefficients
are computed by Horner's rule, without root finding. `row` adds a constant
to (X-s) times a coefficient list, low coefficients first. `cost` counts
rational multiplications and additions/subtractions in this implementation;
shifting the rational real coordinate of the centre costs one more addition.
-/
namespace OMA.S_mo_235845
open Polynomial
noncomputable def poly : List ℚ → ℚ[X]
| [] => 0
| a::l => C a + X * poly l

def row (s : ℚ) (a : ℚ) : List ℚ → List ℚ
| [] => [a]
| b::l => (a-s*b)::row s b l

def shift (s : ℚ) : List ℚ → List ℚ
| [] => []
| a::l => row s a (shift s l)

def cost (s : ℚ) : List ℚ → ℕ
| [] => 0
| _::l => cost s l + 2*(shift s l).length

def isolates (p : ℚ[X]) (z : ℂ) (r : ℚ) (x : ℂ) : Prop :=
 dist x z < r ∧ aeval x p = 0 ∧ ∀ y : ℂ, dist y z < r → aeval y p = 0 → y = x

theorem main : ∀ (x : ℂ) (hx : IsIntegral ℚ x) (l : List ℚ) (a b r : ℚ),
 poly l = minpoly ℚ x → isolates (poly l) ((a:ℂ)+(b:ℂ)*Complex.I) r x →
 ∀ (k : ℕ), 0 < k → ∀ seed : Fin (2^k), let s : ℚ := seed.val
 let q := poly (shift s l)
 x+(s:ℂ) ∈ IntermediateField.adjoin ℚ ({x} : Set ℂ) ∧
 q = minpoly ℚ (x+(s:ℂ)) ∧ isolates q (((a+s:ℚ):ℂ)+(b:ℂ)*Complex.I) r (x+(s:ℂ)) ∧
 cost s l + 1 ≤ l.length^2 + 1 := by sorry
end OMA.S_mo_235845
