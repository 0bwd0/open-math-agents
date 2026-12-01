import Mathlib

/-!
# From time-dependent Hamiltonians to time-dependent symplectic/Poisson structures
Source: https://mathoverflow.net/questions/427457

We ask the universal question on the standard Poisson plane. Every bivector
on the plane is a scalar multiple of the standard coordinate bivector, and
is Poisson (its Jacobiator is a trivector). Thus a jointly smooth scalar
coefficient describes the entire class of smooth families of Poisson tensors,
including the inverses of all smooth families of symplectic forms.
-/
namespace OMA.S_mo_427457
open scoped ContDiff

abbrev Plane := ℝ × ℝ

noncomputable def bracket (h f : Plane → ℝ) (p : Plane) : ℝ :=
  fderiv ℝ h p (1,0) * fderiv ℝ f p (0,1) -
  fderiv ℝ h p (0,1) * fderiv ℝ f p (1,0)

/-- Can every time-dependent Hamiltonian on the standard plane be represented
by a fixed Hamiltonian for a smoothly varying Poisson bracket? -/
theorem main : ∀ H : Plane × ℝ → ℝ, ContDiff ℝ ∞ H →
    ∃ (h : Plane → ℝ) (a : Plane × ℝ → ℝ), ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ a ∧
      ∀ (t : ℝ) (f : Plane → ℝ), ContDiff ℝ ∞ f → ∀ p : Plane,
        bracket (fun q => H (q,t)) f p = a (p,t) * bracket h f p := by sorry

end OMA.S_mo_427457
