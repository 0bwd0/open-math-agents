import Mathlib

/-!
# A hyperplane with only zero determinants

For d=n+1 over F₂, the coordinate hyperplane v₀=0 has exactly 2ⁿ vectors.
Every d-by-d matrix whose columns lie in that hyperplane has determinant 0,
so this set does not determine all field elements. This gives a lower-bound
construction for the question; it does not determine the optimal size.

Source: https://mathoverflow.net/questions/346972
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_346972

theorem main : ∀ n : ℕ,
  Fintype.card {v : Fin (n+1) → ZMod 2 // v 0 = 0} = 2^n ∧
  ∀ A : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod 2),
    (∀ j, A 0 j = 0) → Matrix.det A = 0 := by sorry

end OMA.S_mo_346972