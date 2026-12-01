import Mathlib

/-! # Minimal free resolution of sum of ideals
https://mathoverflow.net/questions/202621

Test determination already on inputs whose resolutions consist of one shifted free
module each. Isomorphic graded resolutions of the sums must induce a graded
isomorphism on the resolved ideals.
-/
namespace OMA.S_mo_202621

abbrev R (n : ℕ) := MvPolynomial (Fin n) ℚ

/-- A one-term graded free resolution with one basis element in degree d:
its augmentation is an isomorphism given by multiplication by the generator. -/
def OneTerm {n : ℕ} (I : Ideal (R n)) (d : ℕ) : Prop :=
  ∃ g : R n, g ≠ 0 ∧ g.IsHomogeneous d ∧ I = Ideal.span {g}

def GrIso {n : ℕ} (I J : Ideal (R n)) : Prop :=
  ∃ e : I ≃ₗ[R n] J, ∀ (a : I) (d : ℕ), (a : R n).IsHomogeneous d ↔
    ((e a : J) : R n).IsHomogeneous d

theorem main : ∀ n : ℕ, 0 < n → ∀ (I J I' J' : Ideal (R n)) (d t : ℕ),
    OneTerm I d → OneTerm J t → OneTerm I' d → OneTerm J' t →
    GrIso (I ⊔ J) (I' ⊔ J') := by sorry

end OMA.S_mo_202621
