import Mathlib

namespace OMA.S_mo_376479

def freeA : FreeGroup (Fin 3) := FreeGroup.of 0
def freeB : FreeGroup (Fin 3) := FreeGroup.of 1
def freeC : FreeGroup (Fin 3) := FreeGroup.of 2

/-- The Artin relations on three generators, together with the sphere relation. -/
def relators : Set (FreeGroup (Fin 3)) :=
  {freeA * freeB * freeA * (freeB * freeA * freeB)⁻¹,
   freeB * freeC * freeB * (freeC * freeB * freeC)⁻¹,
   freeA * freeC * (freeC * freeA)⁻¹,
   freeA * freeB * freeC * freeC * freeB * freeA}

abbrev H4 := PresentedGroup relators

def a : H4 := PresentedGroup.of 0
def b : H4 := PresentedGroup.of 1
def c : H4 := PresentedGroup.of 2

/-- The word used in Bigelow's explicit Burau kernel element. -/
def psi : H4 :=
  a ^ (-3 : ℤ) * b ^ (-2 : ℤ) * c⁻¹ * b * c ^ 4 * b⁻¹ * c * a * b * c ^ 2 *
    b * a⁻¹ * b⁻¹ * c ^ (-2 : ℤ)

def beta : H4 :=
  let x := (b * a) ^ 3
  let y := psi⁻¹ * b * psi
  x * y * x⁻¹ * y⁻¹

/--
https://mathoverflow.net/questions/376479

The question asks whether the square of Bigelow's specific braid is nontrivial
in the four-strand spherical braid group. The group is the presentation in the
question, with two adjacent braid relations, one distant commutation relation,
and the spherical relation. The word for the commutator is from Corollary 6.2 of
https://arxiv.org/abs/math/0012086 and is written as `x * y * x⁻¹ * y⁻¹`.

The MathOverflow reply gave references for the word problem. The square of
this particular braid is determined here.
Credit: @mjkang-estrella
-/
theorem main : beta ^ 2 ≠ 1 := by
  sorry

end OMA.S_mo_376479
