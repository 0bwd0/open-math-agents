import Mathlib
/-! # Computing the annihilator of the juxtaposed matrix cokernel
https://mathoverflow.net/questions/172512
-/
namespace OMA.S_mo_172512
abbrev Rows (m n : ℕ) := Fin m × Fin n
abbrev Cols (m n : ℕ) := (Fin n × Fin n) ⊕ (Fin m × Fin m)
def block {R : Type*} [CommRing R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) : Matrix (Rows m n) (Cols m n) R := fun (i,j) c => match c with
  | .inl (k,l) => if j = l then A i k else 0
  | .inr (k,l) => if i = k then A l j else 0
/-- Compute by row deletion: find syzygies of the remaining rows' column vectors,
evaluate the deleted row on those syzygies, then intersect the resulting ideals. -/
theorem main : ∀ {R : Type*} [CommRing R] [IsLocalRing R] {m n : ℕ}, 0 < m → m ≤ n → (A : Matrix (Fin m) (Fin n) R) →
  let B := block A
  Module.annihilator R ((Rows m n → R) ⧸ LinearMap.range B.mulVecLin) =
    ⨅ p : Rows m n, (LinearMap.ker (B.submatrix (fun i : {q : Rows m n // q ≠ p} => i.val) id).mulVecLin).map ((LinearMap.proj p).comp B.mulVecLin) := by sorry
end OMA.S_mo_172512
