import Mathlib
/-! # Elementary proof of an inequality for the Radon-Hurwitz numbers
https://mathoverflow.net/questions/381253

An elementary bound for the modified question, obtained by doubling the matrix size.
-/
namespace OMA.S_mo_381253

def dimensions (n : ℕ) (sym : Bool) : Set ℕ :=
  {d | ∃ W : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ), Module.finrank ℝ W = d ∧
    (∀ A ∈ W, A ≠ 0 → IsUnit A) ∧ (sym = true → ∀ A ∈ W, A.IsSymm)}

noncomputable def rho (n : ℕ) := sSup (dimensions n false)
noncomputable def rhoH (n : ℕ) := sSup (dimensions n true)

theorem main : ∀ n : ℕ, 0 < n → rhoH n + 1 ≤ rho (n+n) := by sorry

end OMA.S_mo_381253
