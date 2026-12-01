import Mathlib
/-! # Primitive Elements for Galois Extensions
https://mathoverflow.net/questions/117927

Enumerate rational coordinate tuples in any basis of the splitting field. Test the
characteristic polynomial of multiplication by each candidate for irreducibility.
-/
namespace OMA.S_mo_117927
open Polynomial IntermediateField
noncomputable def candidatePoly {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (x : K) : ℚ[X] := (Algebra.lmul ℚ K x).charpoly
theorem main : ∀ (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℚ K),
    (∃ c : Fin (Module.finrank ℚ K) → ℚ, Irreducible (candidatePoly (∑ i, c i • b i))) ∧
    ∀ x : K, (Irreducible (candidatePoly x) ↔ ℚ⟮x⟯ = ⊤) ∧
      (Irreducible (candidatePoly x) → candidatePoly x = minpoly ℚ x ∧
        (candidatePoly x).natDegree = Nat.card (K ≃ₐ[ℚ] K)) := by sorry
end OMA.S_mo_117927
