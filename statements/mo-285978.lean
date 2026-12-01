import Mathlib
/-! # The Metric Extension Lemma of Connes, Gromov and Moscovici
https://mathoverflow.net/questions/285978 -/
namespace OMA.S_mo_285978

def δ {X : Type} (m : MetricSpace X) : X → X → ℝ := m.dist

theorem main : ∀ (Y P : Type) [mY : MetricSpace Y] [MetricSpace P] [LocallyCompactSpace Y] [LocallyCompactSpace P] (Z : Set (Y × P)), IsClosed Z → ∀ (d : MetricSpace Z), d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace Z) → (∀ a b : Z, a.val.2 = b.val.2 → δ d a b = dist a.val.1 b.val.1) → ∃ D : MetricSpace (Y × P), D.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (Y × P)) ∧ (∀ (p : P) (a b : Y), δ D (a,p) (b,p) = dist a b) ∧ ∀ a b : Z, δ d a b ≤ δ D a.val b.val := by sorry
end OMA.S_mo_285978
