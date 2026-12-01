import Mathlib

/-! # Short exact sequence for the structure sheaf of the union of two irreducible subvarieties
https://mathoverflow.net/questions/306788

We express sheaf exactness in its local module form: on any affine chart of the ambient
scheme, take its coordinate ring R and the two defining ideals I,J. The union has ideal
I ⊓ J and the scheme-theoretic intersection has ideal I ⊔ J.
-/
namespace OMA.S_mo_306788
variable {R : Type*} [CommRing R]
noncomputable def res {I J : Ideal R} (h : I ≤ J) : (R ⧸ I) →ₗ[R] (R ⧸ J) :=
  I.liftQ J.mkQ (by simpa using h)
noncomputable def diag (I J : Ideal R) : (R ⧸ (I ⊓ J)) →ₗ[R] ((R ⧸ I) × (R ⧸ J)) :=
  (res (I := I ⊓ J) inf_le_left).prod (res inf_le_right)
noncomputable def diff (I J : Ideal R) : ((R ⧸ I) × (R ⧸ J)) →ₗ[R] (R ⧸ (I ⊔ J)) :=
  (res le_sup_left).comp (LinearMap.fst R _ _) - (res le_sup_right).comp (LinearMap.snd R _ _)
theorem main : ∀ (R : Type*) [CommRing R] (I J : Ideal R),
    Function.Injective (diag I J) ∧ Function.Exact (diag I J) (diff I J) ∧
    Function.Surjective (diff I J) := by sorry
end OMA.S_mo_306788
