import Mathlib

/-! # The group of fixed points of an involution of a Weyl group
https://mathoverflow.net/questions/402224

We test the proposed isomorphism on inner involutions of irreducible type A.
Use the standard realization of Aₙ₋₁ in the sum-zero subspace of ℚⁿ, with
roots eᵢ − eⱼ (i ≠ j), adjacent differences as simple roots, and Weyl group
Sₙ permuting coordinates. If the corrected action is pointwise trivial on
the simple roots, every folding orbit is a singleton and the twisted diagram
is the original diagram. Thus the proposed isomorphism would in particular
imply the statement below.
-/
namespace OMA.S_mo_402224

abbrev Weyl (n : ℕ) := Equiv.Perm (Fin n)

def root {n : ℕ} (i j : Fin n) : Fin n → ℚ := Pi.single i 1 - Pi.single j 1

def act {n : ℕ} (p : Weyl n) (v : Fin n → ℚ) : Fin n → ℚ := v ∘ p.symm

def simple (n : ℕ) : Set (Fin n → ℚ) :=
  {v | ∃ i j : Fin n, i.val + 1 = j.val ∧ v = root i j}

/-- Fixed points of conjugation by the coordinate permutation p. -/
def fixed {n : ℕ} (p : Weyl n) := Subgroup.centralizer ({p} : Set (Weyl n))

theorem main : ∀ n : ℕ, 3 ≤ n → ∀ p w : Weyl n, p * p = 1 →
    (∀ α ∈ simple n, act w (act p α) = α) → Nonempty (fixed p ≃* Weyl n) := by sorry

end OMA.S_mo_402224
