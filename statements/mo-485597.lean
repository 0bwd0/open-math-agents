import Mathlib
/-! # Primitive idempotents in semisimple group algebras
https://mathoverflow.net/questions/485597
-/
namespace OMA.S_mo_485597

def Primitive {A : Type*} [Ring A] (e : A) : Prop :=
  e * e = e ∧ e ≠ 0 ∧ ∀ f g : A, f*f = f → g*g = g → f*g = 0 → g*f = 0 → e = f+g → f = 0 ∨ g = 0

/-- Coefficientwise real part, i.e. the descended average with coefficient conjugation. -/
noncomputable def realPart {G : Type*} (e : MonoidAlgebra ℂ G) : MonoidAlgebra ℝ G :=
  .ofCoeff (e.coeff.mapRange Complex.re Complex.zero_re)

theorem main : ∀ (G : Type) [Group G] [Fintype G] (e : MonoidAlgebra ℂ G),
    Primitive e → (∀ g, e.coeff g⁻¹ = star (e.coeff g)) → Primitive (realPart e) := by sorry
end OMA.S_mo_485597
