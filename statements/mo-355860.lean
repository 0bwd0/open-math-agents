import Mathlib

/-!
# Birkhoff spectra of fat Cantor sets under irrational rotations

Source: https://mathoverflow.net/questions/355860

Question: let `𝕋 = ℝ/ℤ`, let `α` be irrational and let `T_α(x) = x + α` be the rotation by `α`.
For a fat Cantor set `C ⊆ 𝕋` (a Cantor set of positive Lebesgue measure `λ(C)`), let `S_C(x)` be
the set of limit points of the Birkhoff averages `n⁻¹ ∑_{j<n} χ_C(T_αʲ x)`, `n ≥ 1`, and let
`B(C) = ⋃ₓ S_C(x)` be the Birkhoff spectrum of `χ_C`. The Birkhoff ergodic theorem, unique
ergodicity and a Baire category argument give `0, λ(C) ∈ B(C) ⊆ [0, λ(C)]`. Can it happen that
`B(C) = {0, λ(C)}`? `main` states that it can: `B(C) = {0, λ(C)}` for some irrational `α` and some
fat Cantor set `C`. The question also asks whether `B(C) = [0, λ(C)]` can happen; G. Fuhrmann
(arXiv:2512.13309) has shown that it can, for every irrational `α`, and that `B(C)` need not be an
interval, but whether `B(C) = {0, λ(C)}` is possible is not settled there. Only this first question
is stated in `main`.

Conventions:
* `𝕋` is `UnitAddCircle = ℝ/ℤ` with its Haar probability measure, which is Lebesgue measure `λ`.
* A Cantor set is a nonempty compact perfect totally disconnected set. In the circle, compact
  means closed (part of `Perfect`), and nonemptiness follows from `0 < λ(C)`.
* The averages are Mathlib's `birkhoffAverage`, which also has a term for `n = 0` (equal to `0`);
  a single term does not change the set of limit points (`MapClusterPt` at `atTop`).
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_355860

open MeasureTheory Filter

/-- `C` is a fat Cantor set of the circle: closed, perfect, totally disconnected, and of positive
Lebesgue measure. -/
def IsFatCantor (C : Set UnitAddCircle) : Prop :=
  Perfect C ∧ IsTotallyDisconnected C ∧ 0 < volume C

/-- The Birkhoff spectrum `B(C)` of the indicator `χ_C` under the rotation by `α`: the limit points,
over all starting points `x`, of the averages `n⁻¹ ∑_{j<n} χ_C(x + jα)`. -/
def birkhoffSpectrum (α : ℝ) (C : Set UnitAddCircle) : Set ℝ :=
  {y | ∃ x : UnitAddCircle, MapClusterPt y atTop
    (fun n : ℕ => birkhoffAverage ℝ (fun z : UnitAddCircle => z + (α : UnitAddCircle))
      (C.indicator fun _ => (1 : ℝ)) n x)}

theorem main :
    ∃ α : ℝ, Irrational α ∧ ∃ C : Set UnitAddCircle, IsFatCantor C ∧
      birkhoffSpectrum α C = {0, (volume C).toReal} := by
  sorry

end OMA.S_mo_355860
