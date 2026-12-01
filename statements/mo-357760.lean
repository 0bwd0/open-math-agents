import Mathlib

/-!
# Useful notion for locally convex spaces - well known?
[Source](https://mathoverflow.net/questions/357760)
-/

namespace OMA.S_mo_357760

def IsRobust {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (U : Set E) (f : E → F) : Prop :=
  ∀ q : Seminorm ℝ F, Continuous q →
    ∃ (p : Seminorm ℝ E) (ω : ℝ → ℝ),
      Continuous p ∧
      MonotoneOn ω (Set.Ici 0) ∧
      (∀ r ≥ 0, 0 ≤ ω r) ∧
      ∀ x ∈ U, q (f x) ≤ ω (p x)

def MapsVonNBounded {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (U : Set E) (f : E → F) : Prop :=
  ∀ S ⊆ U, Bornology.IsVonNBounded ℝ S → Bornology.IsVonNBounded ℝ (f '' S)

theorem main :
    (∀ (E F : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [LocallyConvexSpace ℝ E]
      [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [LocallyConvexSpace ℝ F] [PolynormableSpace ℝ F]
      (U : Set E) (_hU : IsOpen U) (f : E → F),
      IsRobust U f → MapsVonNBounded U f) ∧
    (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [LocallyConvexSpace ℝ F] [PolynormableSpace ℝ F]
      (U : Set E) (_hU : IsOpen U) (f : E → F),
      IsRobust U f ↔ MapsVonNBounded U f) ∧
    (∃ f : (ℕ → ℝ) → ℝ, Continuous f ∧ MapsVonNBounded Set.univ f ∧ ¬ IsRobust Set.univ f) := by
  sorry

end OMA.S_mo_357760
