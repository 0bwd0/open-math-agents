import Mathlib
/-! # Decomposing large symmetric banded sparse matrices
https://mathoverflow.net/questions/201487

Index the second half in reverse order. Sum and difference coordinates yield two independent half-size applications.
-/
namespace OMA.S_mo_201487
abbrev H := Fin 2621440
abbrev I := Bool × H
def idx : I → ℕ
| (false,i) => i.val
| (true,i) => 5242879-i.val
def band (i j : ℕ) : ℝ := if Nat.dist i j ∈ ([1,512,262144] : List ℕ) then 1 else 0
def A : Matrix I I ℝ := fun i j => band (idx i) (idx j)
def D : Matrix H H ℝ := fun i j => A (false,i) (false,j)
def B : Matrix H H ℝ := fun i j => A (false,i) (true,j)
def plus (x : I → ℝ) : H → ℝ := fun i => x (false,i) + x (true,i)
def minus (x : I → ℝ) : H → ℝ := fun i => x (false,i) - x (true,i)
noncomputable def join (u v : H → ℝ) : I → ℝ
| (false,i) => (u i + v i)/2
| (true,i) => (u i - v i)/2
theorem main : (∀ x : I → ℝ, plus (A.mulVec x) = (D+B).mulVec (plus x) ∧ minus (A.mulVec x) = (D-B).mulVec (minus x) ∧ join (plus x) (minus x) = x) ∧ (∀ u v, plus (join u v) = u ∧ minus (join u v) = v) := by sorry
end OMA.S_mo_201487
