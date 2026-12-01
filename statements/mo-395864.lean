import Mathlib

/-! # How can I show that the map of cut point is continuous?
https://mathoverflow.net/questions/395864

Counterexample family to the claim with finite real codomain: take Euclidean space
with its standard complete Riemannian metric. In the usual identification of each
tangent space with the vector space, the exponential at p sends w to p + w.
-/
namespace OMA.S_mo_395864

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [Nontrivial E] (p : E),
      ¬ ∃ μ : Metric.sphere (0 : E) 1 → ℝ,
        Continuous μ ∧ ∀ v : Metric.sphere (0 : E) 1,
          IsLUB {s : ℝ | 0 < s ∧ dist (p + s • (v : E)) p = s} (μ v) := by
  sorry

end OMA.S_mo_395864
