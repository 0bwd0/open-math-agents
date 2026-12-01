import Mathlib

/-!
MathOverflow 308954, Basic sequence vs uniform boundedness of projections.
Source: https://mathoverflow.net/questions/308954

The question asks whether a biorthogonal sequence of vectors and continuous linear
functionals is a basic sequence exactly when its initial-segment projections are
uniformly bounded in operator norm on the ambient space. The scalar field is real
or complex, expressed with `RCLike`. Natural indices start at zero; `range N` still
selects the first `N` terms, and the additional empty projection is zero.
The closed span is a submodule with its inherited norm. The displayed equivalence
is the claim here. The follow-up asking for additional hypotheses is open ended.

Already answered on MathOverflow by the asker: https://mathoverflow.net/a/308962
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_308954

open scoped BigOperators

def closedSpan {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : ℕ → X) : Submodule 𝕜 X :=
  (Submodule.span 𝕜 (Set.range e)).topologicalClosure

def IsBasicSequence {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : ℕ → X) : Prop :=
  ∃ b : SchauderBasis 𝕜 (closedSpan (𝕜 := 𝕜) e), ∀ n, (b n : X) = e n

def initialProjection {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : ℕ → X) (f : ℕ → X →L[𝕜] 𝕜) (N : ℕ) : X →L[𝕜] X :=
  ∑ n ∈ Finset.range N, (f n).smulRight (e n)

theorem main : ∀ (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : ℕ → X) (f : ℕ → X →L[𝕜] 𝕜),
    (∀ i j, f i (e j) = if i = j then 1 else 0) →
    (IsBasicSequence (𝕜 := 𝕜) e ↔ ∃ C : ℝ, ∀ N, ‖initialProjection e f N‖ ≤ C) := by
  sorry

end OMA.S_mo_308954
