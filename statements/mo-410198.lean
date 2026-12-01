import Mathlib

/-! # Can a multivariable mapping that is linear in each variable separately have a local extrema?
Source: https://mathoverflow.net/questions/410198

We exhibit the phenomenon for n=3 and m=2. Separate affinity is expressed by preservation of every binary affine combination in each argument. The standard product metric gives the usual neighborhoods on these finite-dimensional spaces. -/
namespace OMA.S_mo_410198

theorem main : ∃ f : (ℝ × ℝ × ℝ) → (ℝ × ℝ),
    (∀ x y z a b t : ℝ,
      (f ((1-t)*a+t*b,y,z) = (1-t) • f (a,y,z) + t • f (b,y,z)) ∧
      (f (x,(1-t)*a+t*b,z) = (1-t) • f (x,a,z) + t • f (x,b,z)) ∧
      (f (x,y,(1-t)*a+t*b) = (1-t) • f (x,y,a) + t • f (x,y,b))) ∧
    f 0 ∉ frontier (Set.range f) ∧
    ∃ δ : ℝ, 0 < δ ∧ ¬ ∃ ε : ℝ, 0 < ε ∧ Metric.ball (f 0) ε ⊆ f '' Metric.ball 0 δ := by sorry

end OMA.S_mo_410198
