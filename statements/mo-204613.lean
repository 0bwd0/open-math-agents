import Mathlib
/-! # Scalar multiple of a Young symmetrizer
https://mathoverflow.net/questions/204613
-/
namespace OMA.S_mo_204613
abbrev G (r : ℕ) := Equiv.Perm (Fin r)
structure Tableau (r : ℕ) where
  shape : YoungDiagram
  pos : Fin r ≃ ↥shape.cells
  standard : ∀ i j, (pos i).val ≤ (pos j).val → i ≤ j

def rows {r : ℕ} (T : Tableau r) := Finset.univ.filter (fun p : G r => ∀ i, (T.pos (p i)).val.1 = (T.pos i).val.1)
def cols {r : ℕ} (T : Tableau r) := Finset.univ.filter (fun p : G r => ∀ i, (T.pos (p i)).val.2 = (T.pos i).val.2)
noncomputable def sgn {r : ℕ} (p : G r) : ℂ := ((Equiv.Perm.sign p : ℤˣ) : ℤ)
noncomputable def young {r : ℕ} (T : Tableau r) : MonoidAlgebra ℂ (G r) :=
  ∑ p ∈ rows T, ∑ q ∈ cols T, MonoidAlgebra.single (p*q) (sgn q)
/-- Using the quoted scalar-multiple lemma, compute its scalar by a signed sum. -/
theorem main : ∀ (r : ℕ), 0 < r → ∀ (T : Tableau r) (n : ℂ),
    (∀ y : MonoidAlgebra ℂ (G r), ∃ a : ℂ, young T * y * young T = a • young T) →
    young T * young T = n • young T → ∀ x : MonoidAlgebra ℂ (G r),
    young T * x * young T =
      (n * ∑ p ∈ rows T, ∑ q ∈ cols T, sgn q * x.coeff ((p*q)⁻¹)) • young T := by sorry
end OMA.S_mo_204613
