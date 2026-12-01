import Mathlib

/-! # Find the Range of Function
https://mathoverflow.net/questions/163851

An ideal-membership description of the range: form the indicated ideal from the output coordinates alone and test whether it contains the constant 1 (e.g. by Gröbner basis reduction). -/
namespace OMA.S_mo_163851
open MvPolynomial

noncomputable def row {m : ℕ} (b : Fin m → ℂ) (k : Fin m) : MvPolynomial (Fin m) ℂ :=
  (∏ j ∈ Finset.univ.erase k, (X j - X k)) - C (b k)

theorem main : ∀ m : ℕ, 0 < m →
    Set.range (fun (z : Fin m → ℂ) (k : Fin m) => ∏ j ∈ Finset.univ.erase k, (z j - z k)) =
    {b | (1 : MvPolynomial (Fin m) ℂ) ∉ Ideal.span (Set.range (row b))} := by sorry
end OMA.S_mo_163851
