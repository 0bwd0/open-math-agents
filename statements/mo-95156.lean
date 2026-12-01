import Mathlib

/-! # Conditions for uniform limit of sets
https://mathoverflow.net/questions/95156

A local contraction and synchronized small residuals are sufficient. -/
namespace OMA.S_mo_95156
open Filter
open scoped Topology NNReal
abbrev Poly := MvPolynomial (Fin 2) ℂ
abbrev Plane := ℂ × ℂ
noncomputable def valAt (p : Poly) (z : Plane) : ℂ := MvPolynomial.eval ![z.1,z.2] p
noncomputable def step (p q : Poly) (z : Plane) : Plane :=
  z - (valAt p z, valAt q z)
def Cluster {X : Type*} [TopologicalSpace X] (s : ℕ → Set X) (a : X) : Prop :=
  ∃ (i : ℕ → ℕ) (u : ℕ → X), StrictMono i ∧ (∀ n, u n ∈ s (i n)) ∧ Tendsto u atTop (𝓝 a)
theorem main : ∀ (P Q : ℕ → Poly) (A B : ℂ → Set ℂ),
    (∀ y x, x ∈ A y → Cluster (fun n => {t | valAt (P n) (t,y) = 0}) x) →
    (∀ x y, y ∈ B x → Cluster (fun n => {t | valAt (Q n) (x,t) = 0}) y) →
    (∀ z : Plane, z.1 ∈ A z.2 → z.2 ∈ B z.1 →
      ∃ (i : ℕ → ℕ) (r : ℝ) (k : ℝ≥0), StrictMono i ∧ 0 < r ∧ k < 1 ∧
        Tendsto (fun n => (valAt (P (i n)) z, valAt (Q (i n)) z)) atTop (𝓝 0) ∧
        ∀ n, let T := step (P (i n)) (Q (i n));
          Set.MapsTo T (Metric.closedBall z r) (Metric.closedBall z r) ∧
          LipschitzOnWith k T (Metric.closedBall z r)) →
    ∀ z : Plane, z.1 ∈ A z.2 → z.2 ∈ B z.1 →
      Cluster (fun n => {w | valAt (P n) w = 0 ∧ valAt (Q n) w = 0}) z := by sorry
end OMA.S_mo_95156
