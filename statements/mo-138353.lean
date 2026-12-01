import Mathlib
/-! # Bound on number of multiplications required to generate a matrix algebra from generators?
https://mathoverflow.net/questions/138353 -/
namespace OMA.S_mo_138353
abbrev Mat (D : ℕ) := Matrix (Fin D) (Fin D) ℂ
noncomputable def words {n D : ℕ} (M : Fin n → Mat D) (k : ℕ) : Submodule ℂ (Mat D) :=
  Submodule.span ℂ {x | ∃ l : List (Fin n), l.length ≤ k ∧ (l.map M).prod = x}
theorem main : ∀ (n D : ℕ) [NeZero n] [NeZero D] (M : Fin n → Mat D),
    let A := Algebra.adjoin ℂ (Set.range M)
    words M (Module.finrank ℂ A - 1) = A.toSubmodule ∧
    ∀ k, words M k = words M (k+1) ↔ words M k = A.toSubmodule := by sorry
end OMA.S_mo_138353
