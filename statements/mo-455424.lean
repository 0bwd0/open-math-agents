import Mathlib

/-! # Symmetric monoidal functors from powers of the natural numbers to Set
https://mathoverflow.net/questions/455424

Use the two-object skeleton and its cartesian tensor. The only nontrivial
binary product cone to check (once the point is terminal) is number × number,
with vertex number via the Cantor pairing. -/
namespace OMA.S_mo_455424
universe u
inductive Obj | pt | num

def S : Obj → Type | .pt => Unit | .num => ℕ
def enc : (i : Obj) → S i → ℕ | .pt => fun _ => 0 | .num => id
def dec : (i : Obj) → ℕ → S i | .pt => fun _ => () | .num => id
def l (n : ℕ) := (Nat.pairEquiv.symm n).1
def r (n : ℕ) := (Nat.pairEquiv.symm n).2

/-- Algebraic parameters: an action of the full transformation monoid,
with a constant and a bijective pair of coordinate operators. -/
structure Model (A : Type u) where
  op : (ℕ → ℕ) → A → A
  ident : ∀ a, op id a = a
  comp : ∀ f g a, op (g ∘ f) a = op g (op f a)
  zero : A
  const : ∀ a, op (fun _ => 0) a = zero
  pair : Function.Bijective (fun a => (op l a, op r a))

def V (A : Type u) : Obj → Type u | .pt => PUnit | .num => A
def put {A : Type u} (M : Model A) : (i : Obj) → V A i → A | .pt => fun _ => M.zero | .num => id
def get (A : Type u) : (i : Obj) → A → V A i | .pt => fun _ => PUnit.unit | .num => id

def action {A : Type u} (M : Model A) (i j : Obj) (f : S i → S j) (x : V A i) : V A j :=
  get A j (M.op (enc j ∘ f ∘ dec i) (put M i x))

/-- Classification up to objectwise change of coordinates. The left side
checks the functor and cartesian strong monoidal conditions on raw map data. -/
theorem main : ∀ (F : Obj → Type u) (m : ∀ i j, (S i → S j) → F i → F j),
  ((∀ i x, m i i id x = x) ∧
   (∀ i j k f g x, m i k (g ∘ f) x = m j k g (m i j f x)) ∧
   Nonempty (Unique (F .pt)) ∧
   Function.Bijective (fun x => (m .num .num l x, m .num .num r x))) ↔
  ∃ (A : Type u) (M : Model A) (e : ∀ i, F i ≃ V A i),
    ∀ i j f x, e j (m i j f x) = action M i j f (e i x) := by sorry
end OMA.S_mo_455424
