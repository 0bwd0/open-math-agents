import Mathlib

/-!
# MathOverflow 479774, the bilinear question

Source: https://mathoverflow.net/questions/479774

Given separable real Banach spaces X and Y, let K be the product of their dual
unit balls in the weak-star topology. The question asks whether point evaluations
span a norm-dense subspace of the continuous dual of M, where M consists of the
restrictions to K of bilinear forms that are jointly continuous there.

The balls are subtypes of the weak dual cut out by the closed operator-norm unit
ball in the strong dual. The submodule of real continuous functions on K consists
of functions admitting a bilinear extension to both full duals. It carries the
supremum norm, and its strong dual carries the operator norm.

MathOverflow status: the bilinear question had no posted answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_479774

/-- The dual unit ball in the weak-star topology. -/
abbrev DualBall (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  {f : WeakDual ℝ X // WeakDual.toStrongDual f ∈ Metric.closedBall (0 : StrongDual ℝ X) 1}

instance (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : CompactSpace (DualBall X) :=
  isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) 1)

/-- Jointly continuous restrictions of bilinear forms to the product of the balls. -/
def BilinearRestrictions (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Submodule ℝ C(DualBall X × DualBall Y, ℝ) where
  carrier := {f | ∃ B : WeakDual ℝ X →ₗ[ℝ] WeakDual ℝ Y →ₗ[ℝ] ℝ,
    ∀ p : DualBall X × DualBall Y, f p = B p.1.val p.2.val}
  zero_mem' := ⟨0, fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨B, hB⟩ ⟨D, hD⟩
    refine ⟨B + D, fun p => ?_⟩
    change f p + g p = B p.1.val p.2.val + D p.1.val p.2.val
    rw [hB, hD]
  smul_mem' := by
    rintro c f ⟨B, hB⟩
    refine ⟨c • B, fun p => ?_⟩
    change c • f p = c • B p.1.val p.2.val
    rw [hB]

/-- Evaluation at a pair of dual unit vectors, with the norm of the strong dual. -/
noncomputable def evaluation (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (p : DualBall X × DualBall Y) :
    StrongDual ℝ (BilinearRestrictions X Y) :=
  (ContinuousMap.evalCLM ℝ p).comp (BilinearRestrictions X Y).subtypeL

theorem main : ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y],
    Dense (Submodule.span ℝ (Set.range (evaluation X Y)) :
      Set (StrongDual ℝ (BilinearRestrictions X Y))) := by
  sorry

end OMA.S_mo_479774
