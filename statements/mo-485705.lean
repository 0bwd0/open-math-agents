import Mathlib
/-! # Sublocales corresponding to filters
https://mathoverflow.net/questions/485705 -/
namespace OMA.S_mo_485705

structure LFilter (A : Type*) [Order.Frame A] where
  carrier : Set A
  top_mem : ⊤ ∈ carrier
  upward : ∀ {c d}, c ∈ carrier → c ≤ d → d ∈ carrier
  meet_mem : ∀ {c d}, c ∈ carrier → d ∈ carrier → c ⊓ d ∈ carrier

noncomputable def pre {A : Type*} [Order.Frame A] (F : LFilter A) (a : A) : A :=
  sSup {b | ∃ c ∈ F.carrier, b ⊓ c ≤ a}

def openSub {A : Type*} [Order.Frame A] (c : A) : Set A := {a | c ⇨ a = a}

theorem main : ∀ (A : Type*) [Order.Frame A] (S : Set A),
    ((∃ F : LFilter A, S = {a | pre F a = a}) ↔
      ∃ U : Set A, S = ⋂ c ∈ U, openSub c) ∧
    (((⊥ : A) ∈ S ∧ ∃ F : LFilter A, S = {a | pre F a = a}) ↔
      ∃ U : Set A, (∀ c ∈ U, c ⇨ ⊥ = ⊥) ∧ S = ⋂ c ∈ U, openSub c) := by sorry
end OMA.S_mo_485705
