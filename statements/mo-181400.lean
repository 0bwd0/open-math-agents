import Mathlib

/-!
# Hilbert triples
[Source](https://mathoverflow.net/questions/181400)
-/

namespace OMA.S_mo_181400

open MeasureTheory Set

/-- The canonical continuous linear map `H → V*` induced by `ι : V →L[ℝ] H` via the Riesz
representation `h ↦ (v ↦ ⟪h, ι v⟫_ℝ)`. -/
noncomputable def dualEmbed {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) : H →L[ℝ] StrongDual ℝ V :=
  ((ContinuousLinearMap.compL ℝ V H ℝ).flip ι).comp (innerSL ℝ)

/-- The canonical embedding `V → V*` of a Hilbert triple `V ↪ H ↪ V*`, given by
`v ↦ (w ↦ ⟪ι v, ι w⟫_ℝ)`. -/
noncomputable def tripleEmbed {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) : V →L[ℝ] StrongDual ℝ V :=
  (dualEmbed ι).comp ι

/-- Membership in the Bochner-Sobolev space `W^{1,2}([0, 1]; V, V*)` relative to the
Hilbert triple embedding `tripleEmbed ι : V →L[ℝ] V*`: `u ∈ L^2([0, 1]; V)` and there
exists `u' ∈ L^2([0, 1]; V*)` which is the weak derivative of `tripleEmbed ι ∘ u` on `(0, 1)`. -/
def MemW12 {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (u : ℝ → V) : Prop :=
  MemLp u 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
    ∃ u' : ℝ → StrongDual ℝ V,
      MemLp u' 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ ⊤ φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
          ∫ t in Ioo (0 : ℝ) 1, deriv φ t • tripleEmbed ι (u t) =
            -(∫ t in Ioo (0 : ℝ) 1, φ t • u' t)

theorem main :
    ∀ (V H : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (ι : V →L[ℝ] H),
      Function.Injective ι →
      DenseRange ι →
      Function.Injective (dualEmbed ι) →
      DenseRange (dualEmbed ι) →
      ∀ u : ℝ → V, MemW12 ι u →
        ∃ uCont : ℝ → V, ContinuousOn uCont (Icc (0 : ℝ) 1) ∧
          u =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] uCont := by
  sorry

end OMA.S_mo_181400
