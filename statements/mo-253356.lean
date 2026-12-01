import Mathlib
/-! # Matrices in SL(2,C) with characteristic polynomial defined over a subring
https://mathoverflow.net/questions/253356

Negative criterion: simultaneous descent fails for every subring contained in the reals, in particular the integers, rationals and real number fields.
-/
namespace OMA.S_mo_253356
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
def Descent (R : Subring ℂ) : Prop := ∀ A B : M, A.det = 1 → B.det = 1 → A.trace ∈ R → B.trace ∈ R → (A * B).trace ∈ R → ∃ U : Mˣ, (∀ i j, ((U : M) * A * (↑(U⁻¹) : M)) i j ∈ R) ∧ (∀ i j, ((U : M) * B * (↑(U⁻¹) : M)) i j ∈ R)
theorem main : ∀ R : Subring ℂ, R ≤ Complex.ofRealHom.range → ¬ Descent R := by sorry
end OMA.S_mo_253356
