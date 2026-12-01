import Mathlib

/-! # Is shuffle a Monad?
https://mathoverflow.net/questions/245405

A binary deal follows left/right instructions until the instructions or one
of the decks runs out. An arbitrary finite instruction list is allowed.
Successively interleaving each row with the shuffle of the remaining rows
gives the set of order-preserving shuffles of a list of lists.
-/
namespace OMA.S_mo_245405
open CategoryTheory
universe u

def deal {A : Type u} : List Bool → List A → List A → List A
  | [], xs, ys => xs ++ ys
  | _ :: _, [], ys => ys
  | _ :: _, x :: xs, [] => x :: xs
  | true :: p, x :: xs, y :: ys => x :: deal p xs (y :: ys)
  | false :: p, x :: xs, y :: ys => y :: deal p (x :: xs) ys

def dealRows {A : Type u} (p : ℕ → List Bool) (i : ℕ) : List (List A) → List A
  | [] => []
  | xs :: xss => deal (p i) xs (dealRows p (i+1) xss)

def shuffles {A : Type u} (xss : List (List A)) : Set (List A) :=
  {ys | ∃ p, dealRows p 0 xss = ys}

abbrev L := ofTypeFunctor List.{u}

def P : Type u ⥤ Type u where
  obj A := Set A
  map f := ↾(Set.image f)
  map_id X := by ext s y; simp
  map_comp f g := by ext s y; simp [Set.image_image]

theorem main :
    (∃ σ : (L.{u} ⋙ L) ⟶ (L ⋙ P), ∀ (A : Type u) (xss : List (List A)),
      σ.app A xss = shuffles xss) ∧
    ¬ ∃ μ : (L.{u} ⋙ L) ⟶ L, ∀ (A : Type u) (xss : List (List A)),
      shuffles xss = {μ.app A xss} := by sorry
end OMA.S_mo_245405
