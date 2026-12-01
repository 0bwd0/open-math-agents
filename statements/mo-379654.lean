import Mathlib

namespace OMA.S_mo_379654

/-- https://mathoverflow.net/questions/379654
For a graph edge-covered by three nonempty trees, each tree has one more
vertex than edge. These conditions imply |E|+3 ≤ Σ|V(Tᵢ)| ≤ 3|V|.
In the maximal-planar edge-count case |E|+6=3|V|, the sum is therefore
between 3|V|−3 and 3|V|. The hypotheses state the tree counts explicitly;
planarity and the tree edge-count theorem are not formalized here.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ {V E : Type*} [DecidableEq V] [DecidableEq E]
    (v v₁ v₂ v₃ : Finset V) (e e₁ e₂ e₃ : Finset E),
    v₁ ⊆ v → v₂ ⊆ v → v₃ ⊆ v → e ⊆ (e₁ ∪ e₂) ∪ e₃ →
    e₁.card + 1 = v₁.card → e₂.card + 1 = v₂.card → e₃.card + 1 = v₃.card →
    e.card + 3 ≤ v₁.card + v₂.card + v₃.card ∧
    v₁.card + v₂.card + v₃.card ≤ 3 * v.card ∧
    (3 * v.card = e.card + 6 → 3 * v.card ≤ v₁.card + v₂.card + v₃.card + 3) := by
  sorry

end OMA.S_mo_379654