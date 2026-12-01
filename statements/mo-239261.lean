import Mathlib

/-! # Set of singular points for momentum map (with coisotropic action)
https://mathoverflow.net/questions/239261

We use the local-section property of a submersion: in submersion coordinates,
fixing the fiber coordinate gives a local right inverse through any specified
point. This topological formulation applies to the momentum map to its image
manifold and to any open dense subset of that manifold, in particular the
specified regular locus. -/

namespace OMA.S_mo_239261

open Set

def HasLocalSectionsThroughPoints {M W : Type*} [TopologicalSpace M]
    [TopologicalSpace W] (Φ : M → W) : Prop :=
  ∀ x : M, ∃ (V : Set W) (h : Φ x ∈ V) (s : V → M),
    IsOpen V ∧ Continuous s ∧ s ⟨Φ x, h⟩ = x ∧ ∀ v : V, Φ (s v) = v.val

theorem main : ∀ {M W : Type*} [TopologicalSpace M] [ConnectedSpace M]
    [TopologicalSpace W] (Φ : M → W), Function.Surjective Φ → Continuous Φ →
    HasLocalSectionsThroughPoints Φ → ∀ W₀ : Set W, IsOpen W₀ → Dense W₀ →
    IsOpen (Φ ⁻¹' W₀) ∧ Dense (Φ ⁻¹' W₀) := by sorry

end OMA.S_mo_239261
