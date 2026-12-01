import Mathlib

/-!
Source: https://mathoverflow.net/questions/383561

Does polynomial Fourier decay of a compactly supported probability measure on
the open unit cube imply polynomial Fourier decay after a smooth hypersurface
parametrization with everywhere nonzero Gaussian curvature? The ambient space
has one additional real coordinate. The coordinate pairing uses the usual
Fourier convention, and the maximum norm gives the same decay powers as the
Euclidean norm. Only frequencies of norm at least one are relevant.

Curvature is expressed by the second fundamental form. The differential is
injective, a nonzero normal covector annihilates all first derivatives, and
the Hessian paired with that covector has zero radical. The parametrization
is defined on a neighborhood of the cube using a smooth extension there.

There was no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_383561

open MeasureTheory Set
open scoped ContDiff

abbrev E (d : ℕ) := Fin d → ℝ

def dot {d : ℕ} (a b : E d) : ℝ := ∑ i, a i * b i

def pair {d : ℕ} (a b : E d × ℝ) : ℝ := dot a.1 b.1 + a.2*b.2

noncomputable def osc (t : ℝ) : ℂ := (Real.fourierChar (-t) : ℂ)

noncomputable def direction {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E d → F) (x v : E d) := deriv (fun t : ℝ => f (x+t • v)) 0

def curved {d : ℕ} (γ : E d → E d × ℝ) (x : E d) : Prop :=
  Function.Injective (direction γ x) ∧ ∃ n : E d × ℝ, n ≠ 0 ∧
    (∀ v, direction (fun y => pair n (γ y)) x v = 0) ∧
    ∀ v, (∀ w, direction (fun y => direction (fun z => pair n (γ z)) y v) x w = 0) → v = 0

def decays {F : Type*} [SeminormedAddCommGroup F] (f : F → ℂ) (a : ℝ) : Prop :=
  ∃ C : ℝ, ∀ u, 1 ≤ ‖u‖ → ‖u‖ ^ (a/2) * ‖f u‖ ≤ C

theorem main : ∀ (d : ℕ), 0 < d → ∀ (μ : Measure (E d)) [IsProbabilityMeasure μ],
    (∃ K : Set (E d), IsCompact K ∧ K ⊆ {x | ∀ i, x i ∈ Ioo 0 1} ∧ ∀ᵐ x ∂μ, x ∈ K) →
    ∀ γ : E d → E d × ℝ,
    (∀ x ∈ {x : E d | ∀ i, x i ∈ Icc 0 1}, ContDiffAt ℝ ∞ γ x ∧ curved γ x) →
    ∀ α : ℝ, 0 < α → decays (fun u => ∫ x, osc (dot u x) ∂μ) α →
    ∃ β : ℝ, 0 < β ∧ decays (fun u => ∫ x, osc (pair u (γ x)) ∂μ) β := by
  sorry

end OMA.S_mo_383561
