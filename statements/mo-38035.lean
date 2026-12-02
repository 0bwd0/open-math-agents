import Mathlib
/-! # A question about the smash product
https://mathoverflow.net/questions/38035 -/
namespace OMA.S_mo_38035
open scoped TensorProduct
open TensorProduct
variable {K H A : Type} [Field K] [Ring H] [HopfAlgebra K H] [Ring A] [Algebra K A]
abbrev D (K H : Type) [Field K] [AddCommGroup H] [Module K H] := Module.Dual K H
abbrev B (K A H : Type) [Field K] [AddCommGroup A] [Module K A] [AddCommGroup H] [Module K H] := (A ⊗[K] H) ⊗[K] D K H
-- Cosemisimplicity in the regular left comodule: subcomodules have comodule projections.
def Cosemisimple (K H : Type) [Field K] [Ring H] [HopfAlgebra K H] : Prop :=
  ∀ S : Submodule K H, (∀ x ∈ S, Coalgebra.comul (R := K) x ∈ LinearMap.range (TensorProduct.map (LinearMap.id : H →ₗ[K] H) S.subtype)) →
  ∃ p : H →ₗ[K] S, (∀ x : S, p x = x) ∧ ∀ x, TensorProduct.map LinearMap.id (S.subtype.comp p) (Coalgebra.comul (R := K) x) = Coalgebra.comul (R := K) (p x : H)
noncomputable def slice (act : H →ₗ[K] A →ₗ[K] A) (b : A) : H →ₗ[K] A := (LinearMap.applyₗ b).comp act
noncomputable def twist (act : H →ₗ[K] A →ₗ[K] A) (b : A) : H →ₗ[K] A ⊗[K] H := (TensorProduct.map (slice act b) LinearMap.id).comp Coalgebra.comul
-- Restriction of the iterated smash multiplication to the embedded A. The dual acts on A by its counit.
noncomputable def leftA (b : A) : B K A H →ₗ[K] B K A H := TensorProduct.map (TensorProduct.map (LinearMap.mul K A b) LinearMap.id) LinearMap.id
noncomputable def rightA (act : H →ₗ[K] A →ₗ[K] A) (b : A) : B K A H →ₗ[K] B K A H := TensorProduct.map (((TensorProduct.map (LinearMap.mul' K A) LinearMap.id).comp (TensorProduct.assoc K A A H).symm.toLinearMap).comp (TensorProduct.map LinearMap.id (twist act b))) LinearMap.id
 theorem main : ∀ (K H A : Type) [Field K] [IsAlgClosed K] [Ring H] [HopfAlgebra K H] [FiniteDimensional K H] [IsSemisimpleRing H] [Ring A] [Algebra K A] [FiniteDimensional K A], Cosemisimple K H → ∀ act : H →ₐ[K] Module.End K A,
 (∀ h, act h 1 = Coalgebra.counit (R := K) h • (1:A)) → (∀ h a b, act h (a*b) = LinearMap.mul' K A (TensorProduct.map (slice act.toLinearMap a) (slice act.toLinearMap b) (Coalgebra.comul h))) →
 ∃ (i : A →ₗ[K] B K A H) (r : B K A H →ₗ[K] A), r.comp i = LinearMap.id ∧ (∀ a b, i (a*b) = leftA a (i b) ∧ i (a*b) = rightA act.toLinearMap b (i a)) ∧ ∀ a x, r (leftA a x) = a * r x ∧ r (rightA act.toLinearMap a x) = r x * a := by sorry
end OMA.S_mo_38035
