import Mathlib
/-! # Invariant theory in universal algebra
https://mathoverflow.net/questions/365434

A sufficient condition: an equivariant generating family with an ordered occurrence
trace (operations concatenate the traces of their arguments). This applies in
particular to free algebras for theories whose identities preserve the word of
variable occurrences. The fixed basis letters then generate all invariants and
inherit the relative universal property when the original family is free.
-/
namespace OMA.S_mo_365434
universe u
structure Alg (S : Type u) (ar : S → ℕ) (A : Type u) where
  op : (s : S) → (Fin (ar s) → A) → A
inductive Term (S : Type u) (ar : S → ℕ) : Type u where
  | var : ℕ → Term S ar
  | app : (s : S) → (Fin (ar s) → Term S ar) → Term S ar

def eval {S A : Type u} {ar : S → ℕ} (a : Alg S ar A) (v : ℕ → A) : Term S ar → A
  | .var i => v i
  | .app s t => a.op s (fun i => eval a v (t i))

def Models {S A : Type u} {ar : S → ℕ} (a : Alg S ar A) (E : Set (Term S ar × Term S ar)) :=
  ∀ e ∈ E, ∀ v, eval a v e.1 = eval a v e.2

def Hom {S A B : Type u} {ar : S → ℕ} (a : Alg S ar A) (b : Alg S ar B) (f : A → B) :=
  ∀ s v, f (a.op s v) = b.op s (fun i => f (v i))

def Generates {S A : Type u} {I : Type*} {ar : S → ℕ} (a : Alg S ar A) (x : I → A) :=
  ∀ P : A → Prop, (∀ i, P (x i)) → (∀ s v, (∀ i, P (v i)) → P (a.op s v)) → ∀ z, P z

def FreeOn {S A : Type u} {I : Type*} {ar : S → ℕ} (E : Set (Term S ar × Term S ar)) (a : Alg S ar A) (x : I → A) :=
  Models a E ∧ Generates a x ∧ ∀ (B : Type u) [Nonempty B] (b : Alg S ar B), Models b E → ∀ y : I → B, ∃! f : A → B, Hom a b f ∧ ∀ i, f (x i) = y i

abbrev Fix (G A : Type*) [Group G] [MulAction G A] := {z : A // ∀ g : G, g • z = z}

def fixedAlg {S A G : Type u} {ar : S → ℕ} [Group G] [MulAction G A] (a : Alg S ar A)
    (h : ∀ g : G, Hom a a (g • ·)) : Alg S ar (Fix G A) where
  op s v := ⟨a.op s (fun i => (v i).val), fun g => (h g s _).trans (congrArg (a.op s) (funext (fun i => (v i).property g)))⟩

def fixedGen {G A : Type u} {n : ℕ} [Group G] [MulAction G A] [MulAction G (Fin n)]
    (x : Fin n → A) (h : ∀ (g : G) i, x (g • i) = g • x i) (i : Fix G (Fin n)) : Fix G A :=
  ⟨x i, fun g => (h g i).symm.trans (congrArg x (i.property g))⟩

theorem main : ∀ (S : Type u) [Finite S] (ar : S → ℕ) (E : Set (Term S ar × Term S ar))
    (A G : Type u) [Nonempty A] [Group G] [Finite G] [MulAction G A] (a : Alg S ar A), Models a E →
    ∀ (ha : ∀ g : G, Hom a a (g • ·)) (n : ℕ) [MulAction G (Fin n)] (x : Fin n → A)
      (hx : ∀ (g : G) i, x (g • i) = g • x i), Generates a x →
    (∃ w : A → List (Fin n), (∀ i, w (x i) = [i]) ∧ ∀ s v, w (a.op s v) = (List.ofFn (fun i => w (v i))).flatten) →
    Nonempty (Fix G A) → Generates (fixedAlg a ha) (fixedGen x hx) ∧
      (FreeOn E a x → FreeOn E (fixedAlg a ha) (fixedGen x hx)) := by sorry
end OMA.S_mo_365434
