import Mathlib
/-! # Matrix-tree for matrices with constant diagonal
https://mathoverflow.net/questions/134972

`none` is the new ground vertex. `cover` enumerates signed cycle covers
with column `i` forced into row `j` in the numerator (the forced arc
has unit weight). -/
namespace OMA.S_mo_134972
variable {n : Type*} [Fintype n] [DecidableEq n]
def lap (w : Option n → Option n → ℚ) (u v : Option n) : ℚ :=
  if u = v then ∑ x, w u x else -w u v
def cover (A : Matrix n n ℚ) : ℚ :=
  ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ k, A (σ k) k
theorem main : ∀ (A : Matrix n n ℚ), A.IsSymm →
    (∀ i, A i i = 1) → (∀ i j, A i j = 0 ∨ A i j = -1 ∨ A i j = 1) →
    A.det ≠ 0 →
    (∃ w : Option n → Option n → ℚ, (∀ u v, w u v = w v u) ∧
      (∀ u, w u u = 0) ∧ ∀ i j, lap w (some i) (some j) = A i j) ∧
    ∀ i j, A⁻¹ i j = (∑ σ : Equiv.Perm n, if σ i = j then
      Equiv.Perm.sign σ • ∏ k ∈ Finset.univ.erase i, A (σ k) k else 0) / cover A := by sorry
end OMA.S_mo_134972
