import Mathlib
/-! # Pulling out factors in a Noetherian Domain
https://mathoverflow.net/questions/41645
-/
namespace OMA.S_mo_41645
variable {R : Type*} [Ring R]
def Irred (S : Subring R) (x : R) : Prop :=
  ∀ (s : S) (y : R), (s : R) * y = x → IsUnit s
def Factors (S : Subring R) (r : R) : Prop :=
  ∃ (a : S) (x : R), (a : R) * x = r ∧ Irred S x ∧
    ∀ (b : S) (y : R), (b : R) * y = r → Irred S y →
      ∃ u : Sˣ, b = a * ↑u ∧ x = ((↑u : S) : R) * y
/-- The overlap of two extended principal right ideals is covered by extensions
of principal right ideals contained in their intersection downstairs. -/
def Overlap (S : Subring R) : Prop :=
  ∀ (a b : S) (r : R), (a : R) ∣ r → (b : R) ∣ r →
    ∃ c : S, a ∣ c ∧ b ∣ c ∧ (c : R) ∣ r
theorem main : ∀ (R : Type*) [Ring R] [IsDomain R] [IsNoetherianRing R]
    (S : Subring R) [IsNoetherianRing S],
    ((∀ r : R, r ≠ 0 → Factors S r) ↔
      (∀ s : S, IsUnit (s : R) → IsUnit s) ∧ Overlap S) ∧
    ((∀ r : R, Factors S r) ↔ S = ⊤) := by sorry
end OMA.S_mo_41645
