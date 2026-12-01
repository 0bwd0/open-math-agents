import Mathlib

/-! # Covering base sets with a subset family satisfying a partial covering property
https://mathoverflow.net/questions/467955 -/

namespace OMA.S_mo_467955
open Finset

def Partial {α ι : Type} [DecidableEq α] (X : Finset α) (I : Finset ι) (F : ι → Finset α) : Prop :=
  ∀ Y ⊆ X, ∃ i ∈ I, Y.card ≤ 100 * (Y ∩ F i).card

def Covers {α ι : Type} (X : Finset α) (F : ι → Finset α) (J : Finset ι) : Prop :=
  ∀ x ∈ X, ∃ i ∈ J, x ∈ F i

def base (k : ℕ) : Finset (Finset (Fin (2*k))) := univ.filter (fun s => k ≤ s.card)
def block (k : ℕ) (i : Fin (2*k)) := (base k).filter (fun s => i ∈ s)

theorem main :
    (∀ k : ℕ, 0 < k → (base k).card ≤ 2^(2*k) ∧
      Partial (base k) univ (block k) ∧
      ∀ J : Finset (Fin (2*k)), Covers (base k) (block k) J → k < J.card) ∧
    (∀ {α ι : Type} [DecidableEq α] [DecidableEq ι] (X : Finset α) (I : Finset ι)
      (F : ι → Finset α) (d : ℕ), (∀ i ∈ I, F i ⊆ X) → Partial X I F →
      (∀ x ∈ X, (I.filter (fun i => x ∈ F i)).card ≤ d) →
      ∃ J ⊆ I, J.card ≤ 100*d ∧ Covers X F J) := by sorry
end OMA.S_mo_467955
