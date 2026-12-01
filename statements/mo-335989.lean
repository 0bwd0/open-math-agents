import Mathlib

/-! # 0-"norm" minimization with least-squares regularization
https://mathoverflow.net/questions/335989

`block j` names the block containing column `j`; surjectivity says all row blocks
are nonempty. This also permits a common permutation of the columns. The answer
is the strictly positive part of the solution set of the normal equations.
-/
namespace OMA.S_mo_335989

open scoped BigOperators

def blockMatrix {L K : ℕ} (block : Fin K → Fin L) : Matrix (Fin L) (Fin K) ℝ :=
  fun i j => if block j = i then 1 else 0

noncomputable def objective {L K : ℕ} (A B : Matrix (Fin L) (Fin K) ℝ)
    (c : Fin L → ℝ) (α : ℝ) (x : Fin K → ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun i => A.mulVec x i ≠ 0)).card : ℝ) +
    α * ∑ i, (B.mulVec x i - c i)^2

theorem main : ∀ (L K : ℕ), 0 < L → L < K → ∀ (block : Fin K → Fin L),
    Function.Surjective block → ∀ (B : Matrix (Fin L) (Fin K) ℝ) (c : Fin L → ℝ)
    (α : ℝ), 0 < α → ∀ (x : Fin K → ℝ), (∀ j, 0 < x j) →
    ((∀ y : Fin K → ℝ, (∀ j, 0 < y j) → objective (blockMatrix block) B c α x ≤
        objective (blockMatrix block) B c α y) ↔
      ∀ j, ∑ i, B i j * (B.mulVec x i - c i) = 0) := by sorry

end OMA.S_mo_335989
