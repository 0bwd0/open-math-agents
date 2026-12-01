import Mathlib

/-!
# Is keeping the kernel fixed an open condition for maps of vector bundles?
[Source](https://mathoverflow.net/questions/354045)

Negative answer: even for trivial real line bundles over `ℝ`, where `C^∞(ℝ)`-linear maps
of sections are multiplication by smooth functions `a : ℝ → ℝ`, there exists a smooth `a`
such that for every `p : ℕ` and `δ > 0`, there is a smooth `b` agreeing with `a` outside `[0, 1]`
and within `δ` of `a` in all derivatives up to order `p` globally on `ℝ` (hence arbitrarily close
in both the weak/compact-open and strong Whitney `C^p` topologies) such that
`ker(A) ⊆ ker(B)` yet `ker(A) ≠ ker(B)`.
-/

namespace OMA.S_mo_354045

open scoped ContDiff

/-- The kernel of multiplication by `a` on smooth sections `C^∞(ℝ, ℝ)` of the trivial line bundle. -/
def mulKernel (a : ℝ → ℝ) : Set (ℝ → ℝ) :=
  { f | ContDiff ℝ ∞ f ∧ ∀ x : ℝ, a x * f x = 0 }

theorem main : ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧
    ∀ (p : ℕ) (δ : ℝ), 0 < δ →
      ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧
        (∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → b x = a x) ∧
        (∀ k ≤ p, ∀ x : ℝ, |iteratedDeriv k b x - iteratedDeriv k a x| < δ) ∧
        mulKernel a ⊆ mulKernel b ∧
        mulKernel a ≠ mulKernel b := by
  sorry

end OMA.S_mo_354045
