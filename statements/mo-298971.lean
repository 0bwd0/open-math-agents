import Mathlib

/-! # Closing Subsets Under Operations
https://mathoverflow.net/questions/298971

In the equivalent two-operation formulation we give an exact closure-operator criterion,
and a sufficient identity criterion: idempotence of the generating operation together
with rectangular interchange of the two operations.
-/
namespace OMA.S_mo_298971

variable {A : Type*} {n : ℕ}

def Closed (f : (Fin n → A) → A) (S : Set A) : Prop :=
  ∀ a, (∀ i, a i ∈ S) → f a ∈ S

def stage (f : (Fin n → A) → A) (S : Set A) : ℕ → Set A
  | 0 => S
  | k+1 => stage f S k ∪ {x | ∃ a, (∀ i, a i ∈ stage f S k) ∧ f a = x}

 def cl (f : (Fin n → A) → A) (S : Set A) : Set A := ⋃ k, stage f S k

theorem main : ∀ {A : Type*} {n m : ℕ} (f : (Fin n → A) → A) (g : (Fin m → A) → A),
    ((∀ S, Closed g S → Closed g (cl f S)) ↔
      ∀ S, cl g (cl f S) ⊆ cl f (cl g S)) ∧
    ((∀ x, f (fun _ => x) = x) →
      (∀ a : Fin m → Fin n → A, g (fun j => f (a j)) = f (fun i => g (fun j => a j i))) →
      ∀ S, Closed g S → Closed g (cl f S)) := by sorry

end OMA.S_mo_298971
