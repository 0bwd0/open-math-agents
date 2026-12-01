import Mathlib

/-! # Centraliser of a maximal k-split torus of a reductive k-group
https://mathoverflow.net/questions/422031

Test the proposed equality on the split connected reductive groups GLₙ and their
standard maximal split diagonal tori. On the algebraic centralizer side one
tests commutation after every scalar extension to a commutative k-algebra.
-/
namespace OMA.S_mo_422031

abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

def centralizerPoints (n : ℕ) (k : Type) [Field k] : Set (Mat n k)ˣ :=
  {g | ∀ (R : Type) [CommRing R] [Algebra k R] (t : Fin n → Rˣ),
    Commute ((↑g : Mat n k).map (algebraMap k R)) (Matrix.diagonal (fun i => (t i : R)))}

def pointCentralizer (n : ℕ) (k : Type) [Field k] : Set (Mat n k)ˣ :=
  {g | ∀ t : Fin n → kˣ, Commute (↑g : Mat n k) (Matrix.diagonal (fun i => (t i : k)))}

theorem main : ∀ (k : Type) [Field k] (n : ℕ), 2 ≤ n →
    centralizerPoints n k = pointCentralizer n k := by sorry

end OMA.S_mo_422031
