import Mathlib
/-! # Continuous function on a complex space that is holomorphic on the complement of a closed subspace
https://mathoverflow.net/questions/303349

Use embedded reduced analytic local models. Holomorphic scalar functions on such a model are locally restrictions of ambient holomorphic functions. Both the question and the conclusion are local, and a counterexample among reduced spaces suffices.
-/
namespace OMA.S_mo_303349
open Filter Topology
/-- Locally a common zero locus of finitely many holomorphic germs. -/
def AnalyticSet {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Set E) : Prop :=
  ∀ p ∈ S, ∃ n : ℕ, ∃ g : Fin n → E → ℂ, (∀ i, AnalyticAt ℂ (g i) p) ∧ ∀ᶠ q in 𝓝 p, (q ∈ S ↔ ∀ i, g i q = 0)

def HoloAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E} (f : S → ℂ) (p : S) : Prop :=
  ∃ g : E → ℂ, AnalyticAt ℂ g p.val ∧ ∀ᶠ q in 𝓝 p, f q = g q.val

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (X Y : Set E), AnalyticSet X → AnalyticSet Y → Y ⊆ X → IsClosed Y → ∀ f : X → ℂ, Continuous f → (∀ p : X, p.val ∉ Y → HoloAt f p) → ∀ p : X, HoloAt f p := by sorry
end OMA.S_mo_303349
