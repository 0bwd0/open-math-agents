import Mathlib
/-! # Left multiplication Fréchet Differentiable
Source: https://mathoverflow.net/questions/252077

Real scalar left multipliers are identified with their scalar. In the displayed equation the Moore–Penrose inverse of a scalar is its totalized reciprocal. The entries of `b.repr` are the coefficients of the Hilbert basis expansions.
-/
namespace OMA.S_mo_252077

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (b : HilbertBasis ℕ ℝ H) (φ ψ : ℝ → H) (A : ℝ → ℝ), (∀ z i, (A z)⁻¹ * b.repr (φ z) i = b.repr (ψ z) i) → Continuous A := by sorry
end OMA.S_mo_252077
