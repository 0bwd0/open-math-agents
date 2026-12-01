import Mathlib
/-! # Left-invariant Riemannian metric on SL₃(ℝ) under right-translation
https://mathoverflow.net/questions/294677

We give a translation-dependent upper bound and rule out a uniform linear bound,
even for left-invariant distances merely continuous in matrix coordinates. -/
namespace OMA.S_mo_294677
abbrev G := Matrix.SpecialLinearGroup (Fin 3) ℝ

theorem main :
  letI : TopologicalSpace G := TopologicalSpace.induced (fun x : G => x.val) inferInstance;
  ∀ m : MetricSpace G, Continuous (fun x : G => m.dist x 1) →
    (∀ c a b : G, m.dist (c*a) (c*b) = m.dist a b) →
    (∀ x y : G, m.dist (x*y) y ≤ m.dist x 1 + 2 * m.dist y 1) ∧
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ x y : G,
      m.dist x 1 < ε → m.dist (x*y) y < C * ε := by sorry
end OMA.S_mo_294677
