import Mathlib

/-!
# Does the primality of the number of dimensions affect its properties?
[Source](https://mathoverflow.net/questions/311790)
-/

namespace OMA.S_mo_311790

/-- A real vector space is tensor-indecomposable if its dimension is at least 2 and it is not
linearly isomorphic to the tensor product of two real vector spaces of dimension at least 2. -/
noncomputable def TensorIndecomposable (V : Type) [AddCommGroup V] [Module ℝ V] : Prop :=
  2 ≤ Module.finrank ℝ V ∧
    ¬ ∃ (U W : Type) (_ : AddCommGroup U) (_ : Module ℝ U) (_ : AddCommGroup W) (_ : Module ℝ W),
      2 ≤ Module.finrank ℝ U ∧ 2 ≤ Module.finrank ℝ W ∧
      Nonempty (V ≃ₗ[ℝ] TensorProduct ℝ U W)

theorem main :
    ∀ n : ℕ, Nat.Prime n ↔ TensorIndecomposable (EuclideanSpace ℝ (Fin n)) := by
  sorry

end OMA.S_mo_311790
