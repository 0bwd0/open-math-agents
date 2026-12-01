import Mathlib

/-! # Listing all Lattice Points in a Box
https://mathoverflow.net/questions/215733

The scalar type can be the reals, or an exact ordered field representation of the entries embedded in the reals. The search uses field arithmetic, order and integer rounding.
-/
namespace OMA.S_mo_215733
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] {n : ℕ}

def point (A : Matrix (Fin n) (Fin n) K) (k : Fin n → ℤ) : Fin n → K := A.mulVec (fun i => (k i : K))

def bound (A : Matrix (Fin n) (Fin n) K) (i : Fin n) : ℤ := ⌈∑ j, |A.adjugate i j|⌉

def ints (r : ℤ) : Finset ℤ := (Finset.range (2*r.toNat+1)).image (fun t : ℕ => (t : ℤ) - r)

def points (A : Matrix (Fin n) (Fin n) K) : Finset (Fin n → K) :=
  ((Fintype.piFinset (fun i => ints (bound A i))).filter (fun k => ∀ j, |point A k j| ≤ 1)).image (point A)

theorem main : ∀ {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] (e : K →+*o ℝ) (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) K), A.det = 1 →
    (∀ i j, Irrational (e (A i j))) → ∀ x : Fin n → ℝ,
    (∃ y ∈ points A, e ∘ y = x) ↔ (∃ k, e ∘ point A k = x) ∧ (∀ j, |x j| ≤ 1) := by sorry

end OMA.S_mo_215733
