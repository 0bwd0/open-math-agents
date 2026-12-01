import Mathlib
/-! # Hilbert series of the weight 0 sub-algebra of the algebra of functions on GL(N)
https://mathoverflow.net/questions/231681
-/
namespace OMA.S_mo_231681
open scoped BigOperators
abbrev Cell (N : ℕ) := Fin N × Fin N
abbrev Grade (N : ℕ) := ℕ × (Fin N → ℤ)
def grade {N : ℕ} (c : Cell N) (k : ℕ) : Grade N :=
  (k, fun i => (if i = c.1 then (k : ℤ) else 0) - (if i = c.2 then (k : ℤ) else 0))
noncomputable def piece (K : Type*) [Field K] (N d : ℕ) : Submodule K (MvPolynomial (Cell N) K) :=
  Submodule.span K (Set.range (fun a : {a : Cell N → Fin (d+1) // (∑ c, grade c (a c)) = (d,0)} =>
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun c => (a.val c : ℕ))) (1 : K)))
/-- Coefficientwise constant-term formula, truncating each geometric series after degree d. -/
theorem main : ∀ (K : Type*) [Field K] (N : ℕ), 3 < N → ∀ d : ℕ,
  Module.finrank K (piece K N d) =
    (∏ c : Cell N, ∑ k : Fin (d+1), (AddMonoidAlgebra.single (grade c k) 1 : AddMonoidAlgebra ℕ (Grade N))).coeff (d,0) := by sorry
end OMA.S_mo_231681
