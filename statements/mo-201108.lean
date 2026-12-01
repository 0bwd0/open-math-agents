import Mathlib

/-! # Holomorphic curves invariant by lattices
https://mathoverflow.net/questions/201108

We allow arbitrary complex coordinates on a positive-dimensional complex vector space.
A full lattice is the integer span of a real basis. We express projectivity of the
quotient by the Riemann form criterion: there is a positive Hermitian form whose
imaginary part is integral on pairs of lattice generators.
-/
namespace OMA.S_mo_201108

def Polarized {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} (v : ι → E) : Prop :=
  ∃ H : E → E → ℂ,
    (∀ x y z, H x (y + z) = H x y + H x z) ∧
    (∀ x c y, H x (c • y) = c * H x y) ∧
    (∀ x y, H y x = star (H x y)) ∧
    (∀ x ≠ 0, 0 < (H x x).re) ∧
    (∀ i j, ∃ k : ℤ, (H (v i) (v j)).im = k)

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [Nontrivial E] (m : ℕ) (v : Module.Basis (Fin m) ℝ E),
    Polarized v → ∀ f : ℂ → E, Differentiable ℂ f →
    (∀ l ∈ Submodule.span ℤ (Set.range v), (fun x : E => x + l) '' Set.range f = Set.range f) →
    ∃ a b : E, ∀ z, f z = z • a + b := by sorry

end OMA.S_mo_201108
