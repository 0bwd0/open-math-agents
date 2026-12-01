import Mathlib
/-! # The reduced trace of semisimple group algebras
https://mathoverflow.net/questions/485976
-/
namespace OMA.S_mo_485976
open scoped BigOperators
open MonoidAlgebra
/-- Compute the reduced trace and the coefficients of the central unit using any splitting field.
The trace is specified by its defining split-block identity. -/
theorem main : ∀ (K L G : Type) [Field K] [Field L] [Algebra K L] [Group G] [Fintype G]
    [IsSemisimpleRing (MonoidAlgebra K G)] (I : Type) [Fintype I] (d : I → ℕ)
    (_ : ∀ i, 0 < d i)
    (W : MonoidAlgebra L G ≃ₐ[L] (∀ i, Matrix (Fin (d i)) (Fin (d i)) L))
    (ι : MonoidAlgebra K G →ₐ[K] MonoidAlgebra L G)
    (hι : ∀ g c, ι (single g c) = single g (algebraMap K L c))
    (trd : MonoidAlgebra K G →ₗ[K] K)
    (htrd : ∀ x, algebraMap K L (trd x) = ∑ i, (W (ι x) i).trace),
    (∀ x : MonoidAlgebra K G, algebraMap K L (trd x) =
      ∑ g, algebraMap K L (x.coeff g) * ∑ i, (W (single g 1) i).trace) ∧
    ∃ ζ : (MonoidAlgebra K G)ˣ, (∀ x, ζ.val * x = x * ζ.val) ∧
      (∀ a b : MonoidAlgebra K G, trd (a*b) = (a*(b*ζ.val)).coeff 1) ∧
      ∀ g : G, algebraMap K L (ζ.val.coeff g) = ∑ i, (W (single g⁻¹ 1) i).trace := by sorry
end OMA.S_mo_485976
