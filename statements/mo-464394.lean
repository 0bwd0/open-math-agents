import Mathlib

/-! # Error bounds for a Romberg-style improvement of a non-linear approximation
https://mathoverflow.net/questions/464394

On the class of polynomials of degree at most two, even a locally exact even-power
expansion and a uniform order-two estimate do not imply an order-four estimate
with the same error indicator. The step threshold may even depend on the input.
-/
namespace OMA.S_mo_464394
open Polynomial
noncomputable def supSize (g : ℝ → ℝ) : ℝ := sSup (Set.range (fun x => |g x|))
noncomputable def rom (A : ℝ → ℝ[X] → ℝ) (h : ℝ) (f : ℝ[X]) :=
  (4 * A (h/2) f - A h f) / 3

theorem main : ∃ (F : ℝ[X] → ℝ) (A : ℝ → ℝ[X] → ℝ) (G : ℝ[X] → ℝ → ℝ)
    (c₂ c₄ : ℝ[X] → ℝ),
    (∀ a b : ℝ, ∀ x, G (C a + C b * X) x = 0) ∧
    (∀ f, f.natDegree ≤ 2 → BddAbove (Set.range (fun x => |G f x|))) ∧
    (∀ f, f.natDegree ≤ 2 → ∀ h : ℝ, 0 < h → |A h f - F f| ≤ 2*h^2*supSize (G f)) ∧
    (∀ f, f.natDegree ≤ 2 → ∃ δ > (0:ℝ), ∀ h : ℝ, 0 < h → h < δ →
      A h f = F f + c₂ f*h^2 + c₄ f*h^4) ∧
    ¬ ∃ K ≥ (0:ℝ), ∀ f, f.natDegree ≤ 2 → ∃ δ > (0:ℝ), ∀ h : ℝ, 0 < h → h < δ →
      |rom A h f - F f| ≤ K*h^4*supSize (G f) := by sorry
end OMA.S_mo_464394
