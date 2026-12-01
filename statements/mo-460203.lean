import Mathlib
/-! # Intuitionistic proofs versus natural transformations between finite sets
https://mathoverflow.net/questions/460203
-/
namespace OMA.S_mo_460203
/-- Polarized grammar: the sign of a sequent-wide variable is fixed by `s`.
Entering the left of an implication reverses the current sign. -/
inductive F {n : Nat} (s : Fin n → Bool) : Bool → Type where
  | var (i : Fin n) : F s (s i)
  | bot {p} : F s p
  | top {p} : F s p
  | and {p} : F s p → F s p → F s p
  | or {p} : F s p → F s p → F s p
  | imp {p} : F s (!p) → F s p → F s p

def Val {n : Nat} {s : Fin n → Bool} {p} (X : Fin n → FintypeCat) : F s p → Type
  | .var i => X i
  | .bot => Empty
  | .top => Unit
  | .and a b => Val X a × Val X b
  | .or a b => Sum (Val X a) (Val X b)
  | .imp a b => Val X a → Val X b

def Dir (p : Bool) (A B : Type) := if p then (A → B) else (B → A)

noncomputable def act {n : Nat} {s : Fin n → Bool} {X Y : Fin n → FintypeCat}
    (f : ∀ i, Dir (s i) (X i) (Y i)) {p} (a : F s p) : Dir p (Val X a) (Val Y a) := by
  induction a with
  | var i => exact f i
  | @bot p => cases p <;> exact id
  | @top p => cases p <;> exact id
  | @and p a b h k => cases p <;> exact Prod.map h k
  | @or p a b h k => cases p <;> exact Sum.map h k
  | @imp p a b h k => cases p <;> exact fun g x => k (g (h x))

def HVal {n : Nat} {s : Fin n → Bool} {H : Type} [HeytingAlgebra H]
    (v : Fin n → H) {p} : F s p → H
  | .var i => v i
  | .bot => ⊥
  | .top => ⊤
  | .and a b => HVal v a ⊓ HVal v b
  | .or a b => HVal v a ⊔ HVal v b
  | .imp a b => HVal v a ⇨ HVal v b

/-- Heyting-algebra validity is the algebraic soundness/completeness criterion for IPC. -/
theorem main : ∀ (n : Nat) (s : Fin n → Bool) (a b : F s true),
    (∃ t : ∀ X : Fin n → FintypeCat, Val X a → Val X b,
      ∀ (X Y) (f : ∀ i, Dir (s i) (X i) (Y i)) (x : Val X a),
        act f b (t X x) = t Y (act f a x)) →
    ∀ (H : Type) [HeytingAlgebra H] (v : Fin n → H), HVal v a ≤ HVal v b := by sorry
end OMA.S_mo_460203
