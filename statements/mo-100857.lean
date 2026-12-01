import Mathlib

/-! # Is the Toeplitz algebra the representation ring of a Hopf algebra related to SU(2)?
https://mathoverflow.net/questions/100857
-/

namespace OMA.S_mo_100857

open scoped TensorProduct

/-- Convolution describes tensor product of one-dimensional representations in
scalar coordinates; their isomorphism classes are determined by their characters. -/
def tensorChar {H : Type} [Ring H] [Bialgebra ℂ H]
    (f g : H →ₗ[ℂ] ℂ) : H →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map f g ∘ₗ Coalgebra.comul

def tensorPow {H : Type} [Ring H] [Bialgebra ℂ H]
    (f : H →ₗ[ℂ] ℂ) : ℕ → H →ₗ[ℂ] ℂ
  | 0 => Coalgebra.counit
  | n + 1 => tensorChar f (tensorPow f n)

def normalWord {H : Type} [Ring H] [Bialgebra ℂ H]
    (x y : H →ₐ[ℂ] ℂ) (p : ℕ × ℕ) : H →ₗ[ℂ] ℂ :=
  tensorChar (tensorPow x.toLinearMap p.1) (tensorPow y.toLinearMap p.2)

/-- Every finite-dimensional representation is isomorphic to a direct sum of
normal words. Under the one-sided cancellation relation, every tensor word in
the generators reduces to such a word. -/
def Generates {H : Type} [Ring H] [Bialgebra ℂ H] (x y : H →ₐ[ℂ] ℂ) : Prop :=
  ∀ (d : ℕ) (ρ : H →ₐ[ℂ] Module.End ℂ (Fin d → ℂ)),
    ∃ (e : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (p : Fin d → ℕ × ℕ),
      ∀ a v i, (e (ρ a v)) i = normalWord x y (p i) a * (e v) i

/-- The initial existence question; its negation also rules out a realization
with the additional enveloping-algebra maps and restriction properties. -/
theorem main : ∃ (H : Type) (_ : Ring H) (_ : HopfAlgebra ℂ H)
    (X Xdual : H →ₐ[ℂ] ℂ),
    Generates X Xdual ∧
    tensorChar Xdual.toLinearMap X.toLinearMap = Coalgebra.counit ∧
    Function.Injective (normalWord X Xdual) := by sorry

end OMA.S_mo_100857
