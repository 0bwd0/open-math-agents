import Mathlib

/-!
# Basis vectors using anti-commuting operators?
[Source](https://mathoverflow.net/questions/468328)
-/

namespace OMA.S_mo_468328

/-- The vacuum subspace: the joint kernel of all annihilation operators `A i`. -/
def vacuumSubspace {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {N : ℕ} (A : Fin N → Module.End 𝕜 V) : Submodule 𝕜 V :=
  ⨅ i : Fin N, LinearMap.ker (A i)

/-- The ordered product `A_{i₁}^* ⋯ A_{iₖ}^*` for a subset `S = {i₁ < ⋯ < iₖ} ⊆ Fin N`. -/
noncomputable def creationOp {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {N : ℕ} (A : Fin N → Module.End 𝕜 V) (S : Finset (Fin N)) : Module.End 𝕜 V :=
  ((S.sort (· ≤ ·)).map (fun i => LinearMap.adjoint (A i))).prod

/-- In a finite-dimensional inner product space carrying `N` operators satisfying the canonical
anticommutation relations (CAR), any basis `{b_α}` of the vacuum subspace `⋂_i ker(A_i)` generates
a basis `{A_{i₁}^* ⋯ A_{iₖ}^* b_α}` of `V` (which is orthonormal whenever `{b_α}` is orthonormal),
and `dim V = 2^N · dim (⋂_i ker(A_i))`. -/
theorem main :
    ∀ {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
      [FiniteDimensional 𝕜 V] {N : ℕ} (A : Fin N → Module.End 𝕜 V),
      (∀ i j, A i * A j + A j * A i = 0) →
      (∀ i j, LinearMap.adjoint (A i) * LinearMap.adjoint (A j) +
        LinearMap.adjoint (A j) * LinearMap.adjoint (A i) = 0) →
      (∀ i j, A i * LinearMap.adjoint (A j) + LinearMap.adjoint (A j) * A i =
        if i = j then 1 else 0) →
      Module.finrank 𝕜 V = 2 ^ N * Module.finrank 𝕜 (vacuumSubspace A) ∧
      ∀ {ι : Type*} (b : Module.Basis ι 𝕜 (vacuumSubspace A)),
        let v : Finset (Fin N) × ι → V := fun p => creationOp A p.1 (b p.2 : V)
        LinearIndependent 𝕜 v ∧
        Submodule.span 𝕜 (Set.range v) = ⊤ ∧
        (Orthonormal 𝕜 (fun α => (b α : V)) → Orthonormal 𝕜 v) := by
  sorry

end OMA.S_mo_468328
