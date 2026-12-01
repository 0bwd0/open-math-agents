import Mathlib

/-! # Genus of k(T) without Riemann–Roch
https://mathoverflow.net/questions/211255

Use the defining cokernel with S the singleton consisting of infinity. Write u=1/T;
its completed valuation ring consists of the series with no negative coefficients.
-/
namespace OMA.S_mo_211255
open Polynomial
variable (k : Type*) [Field k]

def integral : Submodule k (LaurentSeries k) where
  carrier := {f | ∀ i : ℤ, i < 0 → f.coeff i = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i hi; simp [HahnSeries.coeff_add, hx i hi, hy i hi]
  smul_mem' := by intro c x hx i hi; simp [HahnSeries.coeff_smul, hx i hi]

noncomputable def atInfinity : k[X] →ₗ[k] LaurentSeries k :=
  Polynomial.lsum (fun n => (LinearMap.id : k →ₗ[k] k).smulRight (HahnSeries.single (-(n : ℤ)) (1 : k)))

noncomputable def principal : k[X] →ₗ[k] (LaurentSeries k ⧸ integral k) :=
  (integral k).mkQ.comp (atInfinity k)

theorem main : Function.Surjective (principal k) ∧
    Module.finrank k ((LaurentSeries k ⧸ integral k) ⧸ LinearMap.range (principal k)) = 0 := by sorry
end OMA.S_mo_211255
