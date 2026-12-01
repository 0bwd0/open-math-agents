import Mathlib

/-!
Source: https://mathoverflow.net/questions/261999

Does the matrix series of a trace-class operator converge in trace norm in
a prescribed orthonormal basis? The asker specified square partial sums:
both matrix indices run through the same initial segment of the basis.

We use the nuclear characterization of the trace norm on a Hilbert space:
take the infimum of the sums of products of vector norms over all absolutely
summable rank-one representations. An expansion represents the operator by
its action on every vector. A nonempty set of costs means the operator is
trace class. The finite sets s n exhaust the given basis, so they can be the
first n basis vectors under any enumeration, including a finite basis.
The field can be real or complex. Bill Johnson answered yes in the comments.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_261999

open Filter Topology InnerProductSpace

variable (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

def costs (T : H →L[𝕜] H) : Set ℝ :=
  {c | ∃ (I : Type) (_ : Countable I) (u v : I → H),
    HasSum (fun i => ‖u i‖ * ‖v i‖) c ∧
    ∀ z, HasSum (fun i => inner 𝕜 (v i) z • u i) (T z)}

noncomputable def traceNorm (T : H →L[𝕜] H) : ℝ := sInf (costs 𝕜 T)

noncomputable def squareSum {J : Type*} (b : HilbertBasis J 𝕜 H)
    (T : H →L[𝕜] H) (s : Finset J) : H →L[𝕜] H :=
  ∑ i ∈ s, ∑ j ∈ s, inner 𝕜 (b i) (T (b j)) • rankOne 𝕜 (b i) (b j)

theorem main : ∀ (𝕜 H J : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [Countable J]
    (b : HilbertBasis J 𝕜 H) (s : ℕ → Finset J), Tendsto s atTop atTop →
    ∀ T : H →L[𝕜] H, (costs 𝕜 T).Nonempty →
    Tendsto (fun n => traceNorm 𝕜 (T - squareSum 𝕜 b T (s n))) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_261999

