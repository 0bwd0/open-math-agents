import Mathlib

open MeasureTheory
open scoped ComplexInnerProductSpace

namespace OMA.S_mo_423659

/-- Families of linear operators on the same domain with square-integrable scalar pairings. -/
def WeakL2 (E : Type*) [MeasureSpace E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) : Submodule ℂ (E → D →ₗ[ℂ] H) where
  carrier := {T | ∀ u v, MemLp (fun t => ⟪v, T t u⟫) 2 (volume : Measure E)}
  zero_mem' := by
    intro u v
    simpa only [Pi.zero_apply, LinearMap.zero_apply, inner_zero_right] using
      (MemLp.zero' (μ := (volume : Measure E)) (p := 2) (ε := ℂ))
  add_mem' hT hS := by
    intro u v
    refine MemLp.ae_eq (Filter.Eventually.of_forall fun t => ?_) ((hT u v).add (hS u v))
    simp only [Pi.add_apply, LinearMap.add_apply, inner_add_right]
  smul_mem' c T hT := by
    intro u v
    refine MemLp.ae_eq (Filter.Eventually.of_forall fun t => ?_) ((hT u v).const_smul c)
    simp only [Pi.smul_apply, LinearMap.smul_apply, inner_smul_right, smul_eq_mul]

/-- The L² element obtained from one scalar pairing. -/
noncomputable def pairing {E : Type*} [MeasureSpace E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} (T : WeakL2 E D) (u : D) (v : H) : Lp ℂ 2 (volume : Measure E) :=
  (T.property u v).toLp _

/--
https://mathoverflow.net/questions/423659

Does applying the L² Fourier transform to scalar pairings induce a linear
surjection on the space of weakly square-integrable operator families? A
finite-dimensional real inner product space with its Euclidean volume represents
the parameter space ℝⁿ. The fixed dense domain is a linear subspace
of a complex Hilbert space. The operators are algebraic linear maps on that
domain, which allows unbounded operators. Pairing identities hold almost
everywhere because the scalar Fourier transform acts on L² classes.

This question had no answer on MathOverflow when formalized.
Credit: @mjkang-estrella
-/
theorem main :
    ∀ (E H : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (D : Submodule ℂ H), Dense (D : Set H) →
      ∃ F : WeakL2 E D →ₗ[ℂ] WeakL2 E D, Function.Surjective F ∧
        ∀ (T : WeakL2 E D) (u : D) (v : H),
          (fun k => ⟪v, (F T).val k u⟫) =ᵐ[volume]
            ((Lp.fourierTransformₗᵢ E ℂ) (pairing T u v) : E → ℂ) := by
  sorry

end OMA.S_mo_423659
