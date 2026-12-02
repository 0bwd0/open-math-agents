import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Rank-one isometries of torsion-free CAT(0) groups

Source: https://mathoverflow.net/questions/237867
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

Consider a geometric action of a torsion-free group on a proper CAT(0) space.
If the group is neither virtually cyclic nor contains a copy of ℤ², the
question asks whether some element acts as a rank-one isometry. The CAT(0)
condition is given by the midpoint inequality on a geodesic space.
-/

namespace OMA.S_mo_237867

/-- The geodesic and CAT(0) midpoint conditions. A geodesic segment is an
isometric map from the real interval of length equal to the endpoint distance. -/
def IsCATZero (X : Type*) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ c : Set.Icc (0 : ℝ) (dist x y) → X, Isometry c ∧
    c ⟨0, le_rfl, dist_nonneg⟩ = x ∧ c ⟨dist x y, dist_nonneg, le_rfl⟩ = y) ∧
  ∀ x y m : X, dist x m = dist x y / 2 → dist m y = dist x y / 2 →
    ∀ z : X, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4

/-- A parametrized axis on which `g` acts by translation of positive length. -/
def IsAxis {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (g : G) (a : ℝ → X) : Prop :=
  Isometry a ∧ ∃ length : ℝ, 0 < length ∧ ∀ t : ℝ, g • a t = a (t + length)

/-- The closed Euclidean half-plane with its induced Euclidean metric. -/
abbrev HalfPlane := {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}

/-- The point with horizontal coordinate `t` on the boundary of the half-plane. -/
def boundaryPoint (t : ℝ) : HalfPlane :=
  ⟨WithLp.toLp 2 ![t, (0 : ℝ)], by simp⟩

/-- A rank-one element has an axis, and no axis is the boundary of an
isometrically embedded Euclidean half-plane. -/
def IsRankOne {G X : Type*} [Group G] [MetricSpace X] [MulAction G X] (g : G) : Prop :=
  (∃ a : ℝ → X, IsAxis g a) ∧
    ∀ a : ℝ → X, IsAxis g a →
      ¬ ∃ f : HalfPlane → X, Isometry f ∧ ∀ t : ℝ, f (boundaryPoint t) = a t

theorem main :
    ∀ (G X : Type*) [Group G]
      [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X],
      (∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) →
      IsCATZero X →
      (∀ g : G, Isometry (fun x : X => g • x)) →
      (∀ K : Set X, IsCompact K → {g : G | ∃ x ∈ K, g • x ∈ K}.Finite) →
      (∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, ∃ y ∈ K, g • y = x) →
      (¬ ∃ g : G, (Subgroup.zpowers g).FiniteIndex) →
      (¬ ∃ f : Multiplicative (ℤ × ℤ) →* G, Function.Injective f) →
      ∃ g : G, IsRankOne (X := X) g := by
  sorry

end OMA.S_mo_237867
