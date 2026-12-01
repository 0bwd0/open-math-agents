import Mathlib

/-! # Hecke Operators for Γ₁(N) with character?
https://mathoverflow.net/questions/86096 -/
namespace OMA.S_mo_86096

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

def Delta (N : ℕ) (A : Mat) : Prop :=
  0 < A.det ∧ (A 1 0 : ZMod N) = 0 ∧ (A 0 0 : ZMod N) = 1

def Gamma (N : ℕ) (A : Mat) : Prop :=
  A.det = 1 ∧ (A 1 0 : ZMod N) = 0 ∧ (A 0 0 : ZMod N) = 1 ∧ (A 1 1 : ZMod N) = 1

/-- A function restricted to Delta is a multiplicative extension, compatible with conjugation
(written without inverses as A * G = H * A). -/
def Extends (N : ℕ) (χ : Multiplicative (ZMod N) →* ℂˣ) (f : Mat → ℂˣ) : Prop :=
  (∀ A B, Delta N A → Delta N B → f (A * B) = f A * f B) ∧
  (∀ G, Gamma N G → f G = χ (Multiplicative.ofAdd (G 0 1 : ZMod N))) ∧
  (∀ A G H, Delta N A → Gamma N G → Gamma N H → A * G = H * A →
    f H = χ (Multiplicative.ofAdd (G 0 1 : ZMod N)))

theorem main : ∀ (N : ℕ) [NeZero N] (χ : Multiplicative (ZMod N) →* ℂˣ),
    (∃ f, Extends N χ f) ↔ χ = 1 := by sorry

end OMA.S_mo_86096
