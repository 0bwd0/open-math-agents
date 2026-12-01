import Mathlib

/-! # System of linear equations in positive characteristic
https://mathoverflow.net/questions/370969
-/

namespace OMA.S_mo_370969

theorem main : ∀ (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K),
    (∃! x : Fin n → AlgebraicClosure K, ∀ i : Fin n,
      (∑ j, algebraMap K (AlgebraicClosure K) (A i j) * x j ^ (p ^ i.val)) =
        algebraMap K (AlgebraicClosure K) (b i)) ↔
      (Matrix.of (fun i j : Fin n => (iterateFrobeniusEquiv (AlgebraicClosure K) p i.val).symm
        (algebraMap K (AlgebraicClosure K) (A i j)))).det ≠ 0 := by sorry

end OMA.S_mo_370969
