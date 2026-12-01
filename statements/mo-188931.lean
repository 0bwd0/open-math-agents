import Mathlib

/-!
# Do the moduli of a function on the torus and of its Fourier coefficients determine it?

Source: https://mathoverflow.net/questions/188931

The question (its only remaining part, as the asker says, the Euclidean part being answered in
the negative): for `f ∈ L²(𝕋ⁿ)` on the torus `𝕋ⁿ = ℝⁿ/ℤⁿ`, do the functions
`𝕋ⁿ ∋ x ↦ |f(x)|` and `ℤⁿ ∋ p ↦ |f̂(p)|` determine `f` uniquely?  As in the first paragraph of
the question, uniqueness is meant up to a phase factor (`f` and `λ f` with `|λ| = 1` always give
the same data).

Formalized as the affirmative claim: for every dimension `n` and all `f g ∈ L²(𝕋ⁿ)`, if
`|f| = |g|` almost everywhere and `|f̂(p)| = |ĝ(p)|` for every `p ∈ ℤⁿ`, then `g = λ f` for some
complex `λ` with `|λ| = 1`.

Conventions.
* `𝕋ⁿ` is Mathlib's `UnitAddTorus (Fin n) = Fin n → AddCircle (1 : ℝ)` with its Haar probability
  measure `haar n`, the product of the normalized Haar measures `AddCircle.haarAddCircle` of the
  factors (total mass 1; this is the measure against which `UnitAddTorus.mFourierCoeff`
  integrates, and it equals Lebesgue measure on `ℝⁿ/ℤⁿ`).  `L²(𝕋ⁿ)` is `Lp ℂ 2 (haar n)`, whose
  elements are classes of functions modulo almost everywhere equality.  Hence equality of
  `x ↦ |f(x)|` and `x ↦ |g(x)|` is almost everywhere equality, and the conclusion `g = λ • f` is
  equality in `L²` (almost everywhere equality).
* The Fourier coefficient is Mathlib's `UnitAddTorus.mFourierCoeff f p = ∫ e^{-2πi p·x} f(x) dx`,
  for `p : Fin n → ℤ`.
* `n` ranges over all natural numbers (`n = 0` is the one-point torus, where the claim holds
  trivially); the question does not fix `n`, so the claim is the one for all `n`.
* The reading `uniquely` = `up to a unimodular constant` is the weakest sensible one: a refutation
  of this claim also refutes literal uniqueness.
-/

namespace OMA.S_mo_188931

open MeasureTheory

/-- The Haar probability measure on the torus `𝕋ⁿ = (ℝ/ℤ)ⁿ`. -/
noncomputable abbrev haar (n : ℕ) : Measure (UnitAddTorus (Fin n)) :=
  Measure.pi fun _ => (AddCircle.haarAddCircle : Measure UnitAddCircle)

theorem main : ∀ (n : ℕ) (f g : Lp ℂ 2 (haar n)),
    (∀ᵐ x ∂(haar n), ‖f x‖ = ‖g x‖) →
    (∀ p : Fin n → ℤ, ‖UnitAddTorus.mFourierCoeff f p‖ = ‖UnitAddTorus.mFourierCoeff g p‖) →
    ∃ c : ℂ, ‖c‖ = 1 ∧ g = c • f := by
  sorry

end OMA.S_mo_188931
