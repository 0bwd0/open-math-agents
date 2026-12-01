import Mathlib
/-! # Density of signed measures in dual space
https://mathoverflow.net/questions/391675

Sufficient condition: contractive sampling/reconstruction operators converge strongly to the identity. The approximating signed Radon measures below are even finite sums of point masses.
-/
namespace OMA.S_mo_391675
open Filter Topology Set
/-- Integration against a finite signed atomic measure on the function realization `J`. -/
def Atomic {X B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (J : B →ₗ[ℝ] (X → ℝ)) (L : StrongDual ℝ B) : Prop :=
  ∃ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ), ∀ f, L f = ∑ i, c i * J f (x i)

theorem main : ∀ (X B : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [Nontrivial B]
    (J : B →ₗ[ℝ] (X → ℝ)), Function.Injective J → (∀ f, @Measurable X ℝ (borel X) _ (J f)) →
    ∀ (T : ℕ → (B →L[ℝ] B)), (∀ n, ‖T n‖ ≤ 1) →
    (∀ f, Tendsto (fun n => T n f) atTop (𝓝 f)) →
    (∀ n, ∃ (k : ℕ) (x : Fin k → X) (v : Fin k → B), ∀ f, T n f = ∑ i, J f (x i) • v i) →
    (∀ L : StrongDual ℝ B, ∃ A : ℕ → StrongDual ℝ B,
      (∀ n, Atomic J (A n) ∧ ‖A n‖ ≤ ‖L‖) ∧
      Tendsto (fun n => StrongDual.toWeakDual (A n)) atTop (𝓝 (StrongDual.toWeakDual L))) ∧
    (∀ f : B, IsLUB {r : ℝ | ∃ L : StrongDual ℝ B, Atomic J L ∧ ‖L‖ ≤ 1 ∧ L f = r} ‖f‖) := by sorry
end OMA.S_mo_391675
