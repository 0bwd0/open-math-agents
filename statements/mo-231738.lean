import Mathlib

/-
Title: On a matrix algorithm involving rank-one projections
Source: https://mathoverflow.net/questions/231738

A concrete non-orthogonal tight frame gives a non-rank-one fixed point for the
`p = 1` iteration from the question.
-/
namespace OMA.S_mo_231738

open scoped BigOperators
open Matrix

noncomputable def v : Fin 4 → Fin 2 → ℝ :=
  ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]

noncomputable def proj (w : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => w i * w j / (∑ k : Fin 2, w k * w k)

noncomputable def step (X : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 4 : ℝ) • ∑ r : Fin 4, proj (X.mulVec (v r))

noncomputable def iter : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  | k + 1 => step (iter k)

noncomputable def ip (a b : Fin 2 → ℝ) : ℝ := ∑ k : Fin 2, a k * b k

/-- The proposed rank-one convergence assertion fails for this spanning frame. -/
theorem main :
    (∀ k : ℕ, iter k = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (∀ x : Fin 2 → ℝ, ∃ a b : ℝ, x = a • v 0 + b • v 1) ∧
    (¬ (∀ i j : Fin 4, i ≠ j → ip (v i) (v j) = 0)) ∧
    Matrix.rank ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠ 1 := by
  sorry

end OMA.S_mo_231738
