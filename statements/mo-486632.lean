import Mathlib

/-!
# Angle in a non-positively curved closed Riemannian manifold

MathOverflow question 486632, https://mathoverflow.net/questions/486632
-/

namespace OMA.S_mo_486632

open Bundle Filter Set
open scoped Bundle ContDiff Manifold NNReal Topology

/-- The Bruhat–Tits midpoint characterization of CAT(0) for a complete metric space. -/
def HasCNMidpoints (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X,
    dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 ∧
    ∀ z : X, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4

/-- A metric covering with simply connected total space is the Riemannian universal cover
when its metric and the base metric are length metrics. -/
def IsMetricCover {X M : Type*} [MetricSpace X] [MetricSpace M] (cover : X → M) : Prop :=
  IsCoveringMap cover ∧ Function.Surjective cover ∧
    ∀ x : X, ∃ r > (0 : ℝ), ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
      dist (cover y) (cover z) = dist y z

/-- The values of a unit-speed segment after its endpoint do not enter the angle limit. -/
def IsUnitSegment {X : Type*} [MetricSpace X] (p q : X) (c : ℝ → X) : Prop :=
  c 0 = p ∧ c (dist p q) = q ∧
    ∀ s ∈ Icc 0 (dist p q), ∀ r ∈ Icc 0 (dist p q), dist (c s) (c r) = |s - r|

/-- At a common initial point of two unit-speed geodesics the angle is the limit of
Euclidean comparison angles. At distance r the two compared sides both have length r. -/
def HasInitialAngle {X : Type*} [MetricSpace X] (c d : ℝ → X) (a : ℝ) : Prop :=
  Tendsto (fun r : ℝ => 2 * Real.arcsin (dist (c r) (d r) / (2 * r)))
    (𝓝[>] (0 : ℝ)) (𝓝 a)

/-- The compact manifold is modeled on Euclidean space without boundary. Its universal
cover is CAT(0), equivalently the Riemannian metric has nonpositive sectional curvature.
The angle in the question is defined when the first segment has positive length. -/
theorem main :
    ∀ (n : ℕ) (M : Type) [MetricSpace M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
      [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M]
      (X : Type) [MetricSpace X] [CompleteSpace X] [SimplyConnectedSpace X]
      (cover : X → M), IsMetricCover cover → HasCNMidpoints X →
      ∀ (γ : ℝ≥0 → X), Isometry γ →
      ∀ p : X, p ≠ γ 0 → (∀ t, dist p (γ 0) ≤ dist p (γ t)) →
      ∀ c : ℝ≥0 → ℝ → X, (∀ t, IsUnitSegment p (γ t) (c t)) →
      ∃ A : ℝ≥0 → ℝ, Monotone A ∧ ∀ t, HasInitialAngle (c 0) (c t) (A t) := by
  sorry

end OMA.S_mo_486632

