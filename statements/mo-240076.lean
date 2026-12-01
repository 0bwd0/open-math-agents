import Mathlib

/-! # Irreducible binary quartic form with prescribed I and J-invariants
https://mathoverflow.net/questions/240076
-/
namespace OMA.S_mo_240076
open Polynomial

structure Quartic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

def Quartic.I (f : Quartic) := 12*f.a*f.e - 3*f.b*f.d + f.c^2
def Quartic.J (f : Quartic) := 72*f.a*f.c*f.e + 9*f.b*f.c*f.d - 27*f.a*f.d^2 - 27*f.e*f.b^2 - 2*f.c^3

/-- For a homogeneous quartic not divisible by y, irreducibility is tested by setting y=1. -/
def Quartic.IsIrred (f : Quartic) : Prop := f.a ≠ 0 ∧ Irreducible (C f.a * X^4 + C f.b * X^3 + C f.c * X^2 + C f.d * X + C f.e)

theorem main : ∀ k : ℕ, ∃ f : Quartic, f.IsIrred ∧ f.I = 48*(k : ℤ)+24 ∧ f.J = 0 := by sorry
end OMA.S_mo_240076
