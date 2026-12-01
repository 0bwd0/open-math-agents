import Mathlib
/-!
# An indefinite quasi-Gram matrix in ℓ¹²
For the four ℓ¹-unit vectors (1,0), (-1,0), (0,1), (0,-1), all
pairwise distances are two. Their quasi-Gram matrix has diagonal entries
1 and off-diagonal entries -1. The quadratic form at the all-ones vector
is -8, so this matrix is not positive semidefinite.
Source: https://mathoverflow.net/questions/355416
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_355416

noncomputable def p (i : Bool × Bool) : ℝ × ℝ :=
  if i.1 then (if i.2 then (1,0) else (-1,0))
  else (if i.2 then (0,1) else (0,-1))
noncomputable def l1 (x : ℝ × ℝ) : ℝ := |x.1| + |x.2|
noncomputable def gram (i j : Bool × Bool) : ℝ :=
  (l1 (p i)^2 + l1 (p j)^2 - l1 (p i - p j)^2)/2

theorem main : (∀ i, gram i i = 1) ∧
  (∀ i j, i ≠ j → gram i j = -1) ∧
  (∑ i, ∑ j, gram i j) = -8 := by sorry
end OMA.S_mo_355416