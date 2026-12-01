import Mathlib

/-!
# Genericity of sets without unique mean value
[Source](https://mathoverflow.net/questions/94368)
-/

namespace OMA.S_mo_94368

structure InvariantMean where
  toFun : Set ℤ → ℝ
  nonneg : ∀ A, 0 ≤ toFun A
  univ : toFun Set.univ = 1
  add : ∀ A B, Disjoint A B → toFun (A ∪ B) = toFun A + toFun B
  translate_invariant : ∀ A (k : ℤ), toFun ((· + k) '' A) = toFun A

def HasUniqueMeanValue (A : Set ℤ) : Prop :=
  ∀ μ₁ μ₂ : InvariantMean, μ₁.toFun A = μ₂.toFun A

noncomputable def bernoulliProductMeasure (p : unitInterval) :
    MeasureTheory.Measure (ℤ → Bool) :=
  MeasureTheory.Measure.infinitePi (fun _ : ℤ => ProbabilityTheory.bernoulliMeasure true false p)

theorem main :
    ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1),
      ∀ᵐ ω ∂(bernoulliProductMeasure ⟨p, hp0.le, hp1.le⟩),
        ¬ HasUniqueMeanValue {n : ℤ | ω n = true} := by
  sorry

end OMA.S_mo_94368
