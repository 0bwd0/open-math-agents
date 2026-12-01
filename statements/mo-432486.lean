import Mathlib

/-! # Can the equational theory of commutative rings be unpacked from exponentiation?
https://mathoverflow.net/questions/432486 -/
namespace OMA.S_mo_432486

inductive T where
  | var (i : ℕ) | zero | one | neg (s : T) | add (s t : T) | mul (s t : T) | exp (s t : T)

def Old : T → Prop
  | .var _ => True
  | .exp s t => Old s ∧ Old t
  | _ => False

def New : T → Prop
  | .var _ | .zero | .one => True
  | .neg s => New s
  | .add s t | .mul s t => New s ∧ New t
  | .exp _ _ => False

structure Ops (A : Type) where
  z : A
  o : A
  n : A → A
  a : A → A → A
  m : A → A → A
  e : A → A → A

def val {A} (d : Ops A) (v : ℕ → A) : T → A
  | .var i => v i
  | .zero => d.z
  | .one => d.o
  | .neg s => d.n (val d v s)
  | .add s t => d.a (val d v s) (val d v t)
  | .mul s t => d.m (val d v s) (val d v t)
  | .exp s t => d.e (val d v s) (val d v t)

def natOps : Ops ℕ := ⟨0,1,id,(·+·),(·*·),(·^·)⟩
def ringOps (A : Type) [CommRing A] : Ops A := ⟨0,1,(-·),(·+·),(·*·),fun x _ => x⟩
def Sat {A} (d : Ops A) (s t : T) := ∀ v, val d v s = val d v t
def EModel {A} (d : Ops A) := ∀ s t, Old s → Old t → Sat natOps s t → Sat d s t

def RingLaw (s t : T) := ∀ (A : Type) [CommRing A], Sat (ringOps A) s t

theorem main : ∃ X : Set (T × T), (∀ p ∈ X, Old p.1) ∧
    ∀ s t, New s → New t → ((∀ (A : Type) (d : Ops A), EModel d →
      (∀ p ∈ X, Sat d p.1 p.2) → Sat d s t) ↔ RingLaw s t) := by sorry
end OMA.S_mo_432486
