import Mathlib

/-!
Source: https://mathoverflow.net/questions/412756

Does the classical Neumann test class remain a core for the reflected Brownian
generator if the second normal derivative must also vanish on the boundary?
We write the positive-dimensional half-space as m tangential coordinates and
one nonnegative normal coordinate. On twice continuously differentiable
Neumann functions its generator is half the sum of the second derivatives.

The question gives that the classical Neumann class is a core. Hence the
proposed smaller class is a core precisely when it can approximate every
member of that class uniformly in both function and generator value. We
include the requirement that both vanish at infinity on the half-space, as
required by the ambient space of the generator. Functions are represented
by their twice continuously differentiable extensions. All approximation
and boundary conditions are imposed on the closed half-space.
Already answered at the source, in comments: there is no posted answer, but a
comment by Giorgio Metafune shows that the proposed class is not a core for
d = 1, since there it is a closed proper subspace of the generator domain, and
the asker replied that it is then not a core for d > 1 either. This pair checks
the negative answer in every positive dimension.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_412756

abbrev Tangent (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Full (m : ℕ) := Tangent m × ℝ

noncomputable def dir {m : ℕ} (i : Fin m) (f : Tangent m → ℝ) (x : Tangent m) :=
  fderiv ℝ f x (EuclideanSpace.basisFun (Fin m) ℝ i)

noncomputable def tangLap {m : ℕ} (f : Tangent m → ℝ) (x : Tangent m) :=
  ∑ i, dir i (dir i f) x

noncomputable def generator {m : ℕ} (F : Full m → ℝ) (z : Full m) :=
  (tangLap (fun x => F (x,z.2)) z.1 + deriv (deriv (fun t => F (z.1,t))) z.2) / 2

def Vanishes {m : ℕ} (F : Full m → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S : Set (Full m), IsCompact S ∧
    ∀ z, z ∉ S → 0 ≤ z.2 → |F z| ≤ ε

def Neumann {m : ℕ} (F : Full m → ℝ) : Prop :=
  ContDiff ℝ 2 F ∧ Vanishes F ∧ Vanishes (generator F) ∧
    ∀ x, deriv (fun t => F (x,t)) 0 = 0

def CoreInDimension (m : ℕ) : Prop :=
  ∀ F : Full m → ℝ, Neumann F → ∀ ε : ℝ, 0 < ε →
    ∃ G : Full m → ℝ, Neumann G ∧ (∀ x, deriv (deriv (fun t => G (x,t))) 0 = 0) ∧
      ∀ z, 0 ≤ z.2 → |F z - G z| < ε ∧ |generator F z - generator G z| < ε

theorem main : ∀ m : ℕ, CoreInDimension m := by
  sorry

end OMA.S_mo_412756

