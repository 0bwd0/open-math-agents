import Mathlib

/-! # Compactness-like property for universal generalization?
https://mathoverflow.net/questions/119311 -/

namespace OMA.S_mo_119311
open FirstOrder

def Holds {L : FirstOrder.Language} {D : Type} (M : L.Structure D) (φ : L.Formula (Fin 1)) (d : D) : Prop :=
  letI := M
  φ.Realize (fun _ => d)

theorem main : ∀ (L : FirstOrder.Language.{0,0}) (D : Type) (x : ℕ ≃ D) (φ : L.Formula (Fin 1))
    (M : ℕ → L.Structure D), (∀ n i, i ≤ n → Holds (M n) φ (x i)) →
    ∃ (E : Type) (M' : L.Structure E), Nonempty E ∧ ∀ e, Holds M' φ e := by sorry

end OMA.S_mo_119311
