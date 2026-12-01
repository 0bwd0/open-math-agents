import Mathlib

/-! # The list reaping number?
https://mathoverflow.net/questions/380336

Every witness to list reaping yields a witness to ordinary reaping of no larger size, ruling out strict inequality in ZFC. A two-element list is presented by an injective enumeration indexed by Bool.
-/
namespace OMA.S_mo_380336

universe u

def MonoOn {C : Type u} (f : ℕ → C) (e : Set ℕ) : Prop :=
  ∃ c, ∀ n ∈ e, f n = c

theorem main : ∀ (E : Set (Set ℕ)), (∀ e ∈ E, e.Infinite) →
    ∀ (C : Type u) (L : ℕ → Bool → C), (∀ n, Function.Injective (L n)) →
    (∀ f : ℕ → C, (∀ n, f n ∈ Set.range (L n)) → ∃ e ∈ E, MonoOn f e) →
    ∃ F : Set (Set ℕ), Cardinal.mk F ≤ Cardinal.mk E ∧ (∀ s ∈ F, s.Infinite) ∧
      ∀ b : ℕ → Bool, ∃ s ∈ F, MonoOn b s := by sorry

end OMA.S_mo_380336
