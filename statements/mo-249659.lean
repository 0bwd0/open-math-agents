import Mathlib

/-!
Source: https://mathoverflow.net/questions/249659

Divide the square into congruent grid squares and split each along its rising
diagonal. The formula below gives the continuous affine interpolant on these
triangles, using the nodal hat that equals one at its center and vanishes on
the boundary of the six neighboring triangles. The sum is finite and uses only
function values on the grid. The question asks for uniform approximation and,
for continuously differentiable data, approximation in Lipschitz norm. The
latter means a uniform bound on all difference quotients of the error as well
as its uniform norm. A continuous derivative field within the closed square
encodes the usual boundary convention for continuously differentiable data.
The product norm on the plane is the maximum norm, equivalent to Euclidean norm.

A MathOverflow comment suggested triangulating the square. There was no posted
answer or proof of convergence in Lipschitz norm.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_249659

open Set Filter
abbrev Plane := ℝ × ℝ

noncomputable def mesh (n : ℕ) := (Finset.Icc (0:ℤ) (n+1)).product (Finset.Icc (0:ℤ) (n+1))
noncomputable def node (a r : ℝ) (k : ℤ × ℤ) : Plane := (a+r*k.1, a+r*k.2)

noncomputable def tent (s t : ℝ) := max 0 (1-max (max |s| |t|) |s-t|)

noncomputable def weight (a r : ℝ) (k : ℤ × ℤ) (x : Plane) :=
  tent ((x.1-a)/r-k.1) ((x.2-a)/r-k.2)

noncomputable def interp (a b : ℝ) (n : ℕ) (f : Plane → ℝ) (x : Plane) :=
  let r := (b-a)/(n+1)
  ∑ k ∈ mesh n, weight a r k x * f (node a r k)

theorem main : ∀ (a b : ℝ), a < b → ∀ f : Plane → ℝ,
    let D := Icc (a,a) (b,b)
    ContinuousOn f D →
    (∀ n : ℕ, Continuous (interp a b n f) ∧
      ∀ i j : ℤ, 0 ≤ i → i ≤ (n:ℤ) → 0 ≤ j → j ≤ (n:ℤ) →
        ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
          let r := (b-a)/(n+1)
          interp a b n f (a+r*(i+u),a+r*(j+v)) =
            (1-max u v)*f (node a r (i,j)) + max 0 (u-v)*f (node a r (i+1,j)) +
            max 0 (v-u)*f (node a r (i,j+1)) + min u v*f (node a r (i+1,j+1))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ D, |interp a b n f x - f x| ≤ ε) ∧
    ((∃ A : Plane → Plane →L[ℝ] ℝ, ContinuousOn A D ∧
        ∀ x ∈ D, HasFDerivWithinAt f (A x) D x) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ D, ∀ y ∈ D,
        |(interp a b n f x - f x) - (interp a b n f y - f y)| ≤ ε * dist x y) := by
  sorry

end OMA.S_mo_249659
