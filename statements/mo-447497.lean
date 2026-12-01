import Mathlib

/-! # Endomorphisms of the multiplicative group over a non-reduced complex analytic space
https://mathoverflow.net/questions/447497

In the logarithmic coordinate on the universal cover of the punctured plane,
the pullback of the target coordinate is a truncated polynomial in the base
parameter with entire periodic coefficients. The group law is convolution of
these coefficients, truncated above degree n. -/
namespace OMA.S_mo_447497

noncomputable def period : ℂ := 2 * Real.pi * Complex.I

structure EndCoord (n : ℕ) where
  coeff : Fin (n+1) → ℂ → ℂ
  holo : ∀ i, Differentiable ℂ (coeff i)
  descends : ∀ i, Function.Periodic (coeff i) period
  identity : ∀ i, coeff i 0 = if i = 0 then 1 else 0
  product : ∀ i z w, coeff i (z+w) = ∑ j : Fin (n+1), if h : j.val ≤ i.val then coeff j z * coeff ⟨i.val-j.val, by omega⟩ w else 0

theorem main : ∀ n (F G : EndCoord n), F.coeff 0 = G.coeff 0 → F = G := by sorry

end OMA.S_mo_447497
