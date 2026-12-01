import Mathlib

/-! # The Weil restriction of an elliptic curve over a quadratic finite field
https://mathoverflow.net/questions/340012

Universal polynomial-coordinate version on the indicated affine charts, after
base change to the splitting field. The identities are valid over every test
algebra: `s` is the image of the chosen square root, `t` its inverse, and `h`
is one half. The two embeddings use `s` and `-s`, respectively. No smoothness
assumption is needed for this change of coordinates.
-/
namespace OMA.S_mo_340012

abbrev Four (R : Type*) := R × R × R × R

def productChart {R : Type*} [CommRing R] (a₀ a₁ b₀ b₁ s : R) (P : Four R) : Prop :=
  let (x,y,X,Y) := P
  y^2 = x^3 + (a₀+a₁*s)*x + (b₀+b₁*s) ∧
  Y^2 = X^3 + (a₀-a₁*s)*X + (b₀-b₁*s)

def weilChart {R : Type*} [CommRing R] (a₀ a₁ b₀ b₁ g : R) (P : Four R) : Prop :=
  let (u,w,v,z) := P
  v^2+g*z^2 = u^3+3*g*u*w^2+a₀*u+a₁*g*w+b₀ ∧
  2*v*z = g*w^3+3*u^2*w+a₀*w+a₁*u+b₁

def phi {R : Type*} [CommRing R] (h t : R) (P : Four R) : Four R :=
  let (x,y,X,Y) := P
  ((x+X)*h,(x-X)*h*t,(y+Y)*h,(y-Y)*h*t)

def splitCoords {R : Type*} [CommRing R] (s : R) (P : Four R) : Four R :=
  let (u,w,v,z) := P
  (u+s*w,v+s*z,u-s*w,v-s*z)

theorem main : ∀ (R : Type*) [CommRing R] (a₀ a₁ b₀ b₁ g s t h : R),
    s^2 = g → s*t = 1 → 2*h = 1 →
    Function.LeftInverse (splitCoords s) (phi h t) ∧
    Function.RightInverse (splitCoords s) (phi h t) ∧
    ∀ P, productChart a₀ a₁ b₀ b₁ s P ↔ weilChart a₀ a₁ b₀ b₁ g (phi h t P) := by sorry
end OMA.S_mo_340012
