import Mathlib

/-! # Self adjoint operators in Kasparov-Modules
https://mathoverflow.net/questions/262877

Operator-ideal formulation: take `L` to be the adjointables on the Hilbert
module and `K` its compact endomorphisms. `a` ranges over represented
homogeneous elements; the sign is negative on odd elements. Quantifying
operator by operator avoids any unitality assumption on the representation.
-/
namespace OMA.S_mo_262877

noncomputable def symmPart {L : Type*} [CStarAlgebra L] (T : L) : L :=
  (2⁻¹ : ℝ) • (T + star T)

theorem main : ∀ (L : Type*) [CStarAlgebra L] (K : TwoSidedIdeal L)
    (hstar : ∀ x ∈ K, star x ∈ K) (T a : L) (odd : Bool),
    let e : ℝ := if odd then -1 else 1
    let S := symmPart T
    (T - star T) * a ∈ K → (T - star T) * star a ∈ K →
    (T ^ 2 - 1) * a ∈ K → T * a - e • (a * T) ∈ K →
    IsSelfAdjoint S ∧ (S - T) * a ∈ K ∧ a * (S - T) ∈ K ∧
      (S ^ 2 - 1) * a ∈ K ∧ S * a - e • (a * S) ∈ K := by sorry

end OMA.S_mo_262877
