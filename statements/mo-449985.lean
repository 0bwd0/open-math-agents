import Mathlib

/-! # Cycloid on manifolds
https://mathoverflow.net/questions/449985

We exhibit a Riemannian open interval. In its global coordinate the metric
is `g x * dx²`, so the squared gradient norm is `(deriv f x)^2 / g x`.
The functions below are coordinate representatives, restricted to the interval.
-/
namespace OMA.S_mo_449985

open Set

theorem main :
    ∃ (g f : ℝ → ℝ) (c : ℝ),
      ContDiffOn ℝ ⊤ g (Ioo 0 1) ∧ (∀ x ∈ Ioo 0 1, 0 < g x) ∧
      ContDiffOn ℝ ⊤ f (Ioo 0 1) ∧
      (∃ x ∈ Ioo 0 1, ∃ y ∈ Ioo 0 1, f x ≠ f y) ∧
      ∀ x ∈ Ioo 0 1, f x * (1 + (deriv f x)^2 / g x) = c := by sorry

end OMA.S_mo_449985
