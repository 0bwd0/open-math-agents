import Mathlib
/-! # Tensor products of Noetherian domains
https://mathoverflow.net/questions/291001

A sufficient condition over a common central field: the factors are finite dimensional
division algebras of relatively prime dimensions. No commutativity of either is needed.
-/
namespace OMA.S_mo_291001
open scoped TensorProduct

theorem main : ∀ (k A B : Type*) [Field k] [DivisionRing A] [DivisionRing B]
    [Algebra k A] [Algebra k B] [FiniteDimensional k A] [FiniteDimensional k B],
    Nat.Coprime (Module.finrank k A) (Module.finrank k B) →
    IsDomain (A ⊗[k] B) ∧ IsNoetherianRing (A ⊗[k] B) ∧ IsNoetherianRing (A ⊗[k] B)ᵐᵒᵖ := by sorry
end OMA.S_mo_291001
