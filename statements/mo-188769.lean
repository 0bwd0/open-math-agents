import Mathlib
/-! # Conjugacy class of semisimple elements
https://mathoverflow.net/questions/188769

Test the assertion on the inclusion PGL₃(ℂ) → PGL(M₃(ℂ)) given by conjugation
on the nine-dimensional matrix space. Its differential on traceless representatives
is the commutator operator. Projective conjugators can be represented by invertible
linear maps, and scalar representatives have identical conjugation actions.
-/
namespace OMA.S_mo_188769
abbrev M := Matrix (Fin 3) (Fin 3) ℂ
noncomputable def adOp (H X : M) : M := H * X - X * H
/-- Diagonalizability (semisimplicity) in the defining representation. -/
def Semisimple (H : M) : Prop := ∃ (S : Mˣ) (d : Fin 3 → ℂ), H * (S : M) = (S : M) * Matrix.diagonal d

theorem main : ∀ H K : M, H.trace = 0 → K.trace = 0 → Semisimple H → Semisimple K →
    (∃ A : M ≃ₗ[ℂ] M, ∀ X : M, A (adOp H X) = adOp K (A X)) →
    ∃ B : Mˣ, (B : M) * H = K * (B : M) := by sorry
end OMA.S_mo_188769
