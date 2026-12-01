import Mathlib
/-! # Irreducible variety
https://mathoverflow.net/questions/237097

Use homogeneous representatives and the prime vanishing-ideal criterion for irreducibility of a projective variety (equivalently of its affine cone).
-/
namespace OMA.S_mo_237097
open MvPolynomial
structure Conic (K : Type*) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K

def Conic.val {K : Type*} [Field K] (p : Conic K) (x y z : K) : K :=
  x*(p.a*x+p.b*y+p.d*z) + y*(p.c*y+p.e*z) + p.f*z^2

def Cone {K : Type*} [Field K] (p q : Conic K) (v : Fin 4 → K) : Prop :=
  v 3 * v 0 = p.val (v 0) (v 1) (v 2) ∧ v 3 * v 1 = q.val (v 0) (v 1) (v 2)

def Vanishes {K : Type*} [Field K] (p q : Conic K) (F : MvPolynomial (Fin 4) K) : Prop :=
  ∀ v, Cone p q v → eval v F = 0

def Irred {K : Type*} [Field K] (p q : Conic K) : Prop :=
  ∀ F G, Vanishes p q (F*G) → Vanishes p q F ∨ Vanishes p q G

/-- The point `(0:0:1)` is not attained wherever the indicated projection is defined. -/
theorem main : ∀ (K : Type*) [Field K] [IsAlgClosed K] (p q : Conic K), Irred p q →
    ∀ v, Cone p q v → v 0 = 0 → v 1 = 0 → v 2 ≠ 0 → False := by sorry
end OMA.S_mo_237097
