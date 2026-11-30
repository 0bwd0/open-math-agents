import Mathlib

/-!
# Zariski cancellation problem for affine 3-space over `ℂ`

Source: the cancellation problem of O. Zariski (1949), in the form surveyed by N. Gupta,
*The Zariski Cancellation Problem and related problems in Affine Algebraic Geometry*
(arXiv:2208.14736), and in H. Kraft, *Challenging problems on affine n-space*, Séminaire
Bourbaki 802 (1995). Known: true for `ℂ¹` and `ℂ²` (Abhyankar–Eakin–Heinzer, Fujita,
Miyanishi–Sugie); false for `𝔽_p`-algebras in dimension `≥ 3` (Gupta, 2014); false over `ℂ` in
dimension 4 (OpenAI, *An explicit failure of complex affine-space cancellation*, September
2026, recorded in formal-conjectures). Still open in dimension 3 over fields of characteristic
zero: whether the Koras–Russell cubic threefold times a line is isomorphic to `ℂ⁴` is open
(stated as open in arXiv:2501.09613, 2025, and in the 2026 paper on the holomorphic cancellation
problem, arXiv:2610.12581).

Statement: if `A` is a commutative `ℂ`-algebra with `A[T] ≅ ℂ[x₁, x₂, x₃, x₄]` (as
`ℂ`-algebras), then `A ≅ ℂ[x₁, x₂, x₃]`.

Modelling choices:
* `A` is any commutative `ℂ`-algebra in `Type`; finite generation need not be assumed, since
  `A` is a retract of `A[T]` (send `T ↦ 0`) and hence finitely generated.
* The question is open in both directions; `main` states that cancellation holds, and a proof of
  its negation would settle the problem the other way.
-/

namespace OMA.S_zariski_cancellation_affine_three_space

/-- Zariski cancellation for `𝔸³_ℂ`: `A[T] ≅ ℂ[x₁, …, x₄]` implies `A ≅ ℂ[x₁, x₂, x₃]`. -/
theorem main : ∀ (A : Type) [CommRing A] [Algebra ℂ A],
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) →
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ) := by
  sorry

end OMA.S_zariski_cancellation_affine_three_space
