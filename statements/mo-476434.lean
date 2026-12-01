import Mathlib

/-! # 'Sublinear' and 'superlinear' moduli of continuity
https://mathoverflow.net/questions/476434

Characterizations on metric spaces admitting equal-step subdivisions (in particular geodesic spaces). The limits of the optimal modulus divided by the radius are written in right-hand epsilon-delta form, clearing the positive denominator.
-/
namespace OMA.S_mo_476434

noncomputable def modulus {X : Type*} [MetricSpace X] (f : X → ℝ) (r : ℝ) : ENNReal :=
  ⨆ x : X, ⨆ y : X, ⨆ (_ : dist x y ≤ r), ENNReal.ofReal (dist (f x) (f y))

def Subdivisible (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ n : ℕ, 0 < n → ∃ p : ℕ → X, p 0 = x ∧ p n = y ∧
    ∀ i < n, dist (p i) (p (i+1)) ≤ dist x y / n

theorem main : ∀ (X : Type*) [MetricSpace X], Subdivisible X → ∀ f : X → ℝ, UniformContinuous f →
    ((∀ e : ℝ, 0 < e → ∃ s : ℝ, 0 < s ∧ ∀ r : ℝ, 0 < r → r < s →
      modulus f r ≤ ENNReal.ofReal (e*r)) ↔ ∀ x y, f x = f y) ∧
    ((∀ K : ℝ, 0 < K → ∃ s : ℝ, 0 < s ∧ ∀ r : ℝ, 0 < r → r < s →
      ENNReal.ofReal (K*r) < modulus f r) ↔ ¬ ∃ K : NNReal, LipschitzWith K f) := by sorry
end OMA.S_mo_476434
