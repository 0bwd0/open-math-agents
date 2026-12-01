import Mathlib

/-!
# Sperner families that are inverse images along a surjection

Source: https://mathoverflow.net/questions/425071

The membership profile of a point records which members of the family contain
it. The criterion asks for a subset of size `A` meeting every profile class.
-/
namespace OMA.S_mo_425071

def profile {B : Type*} (T : Set (Set B)) (x : B) : Set (Set B) :=
  {t | t ∈ T ∧ x ∈ t}

theorem main : ∀ (A B : Type*) (T : Set (Set B)), IsAntichain (· ⊆ ·) T →
    ((∃ (f : B → A) (S : Set (Set A)), Function.Surjective f ∧
      IsAntichain (· ⊆ ·) S ∧ Set.preimage f '' S = T) ↔
     ∃ D : Set B, Nonempty (D ≃ A) ∧ ∀ x : B, ∃ d : D, profile T d = profile T x) := by sorry

end OMA.S_mo_425071
