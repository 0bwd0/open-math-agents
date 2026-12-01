import Mathlib

namespace OMA.S_mo_267367

/-- Right ideals described as additive subgroups stable under right multiplication. -/
def Right {R : Type} [Ring R] (I : AddSubgroup R) : Prop := ∀ x ∈ I, ∀ r : R, x*r ∈ I

def Minimal {R : Type} [Ring R] (I : AddSubgroup R) : Prop := Right I ∧ I ≠ ⊥ ∧ ∀ J : AddSubgroup R, Right J → J ≤ I → J ≠ ⊥ → J = I

def soc (R : Type) [Ring R] : AddSubgroup R := ⨆ I : {I : AddSubgroup R // Minimal I}, I.val

/-- A Boolean quotient ring of a prime ring (https://mathoverflow.net/questions/267367).
Primeness is expressed by the sandwich criterion; idempotence modulo the right socle by membership of each square minus its base in the socle. -/
theorem main : ∃ (R : Type) (_ : Ring R), (∀ a b : R, a ≠ 0 → b ≠ 0 → ∃ r, a*r*b ≠ 0) ∧ soc R ≠ ⊥ ∧ soc R ≠ ⊤ ∧ ∀ x : R, x*x-x ∈ soc R := by sorry
end OMA.S_mo_267367
