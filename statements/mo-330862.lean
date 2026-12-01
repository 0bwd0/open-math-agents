import Mathlib

/-! # A factorization game
https://mathoverflow.net/questions/330862
-/
namespace OMA.S_mo_330862
open Polynomial

abbrev P (p : ℕ) := Polynomial (ZMod p)

def Wins (p : ℕ) (B : P p) : Prop := ∀ Q : P p, (∀ i, 9*p < 10*i → Q.coeff i = B.coeff i) → ¬ Q.Splits

def slots (p : ℕ) := p - 1 - (9*p/10)
abbrev Vec (p : ℕ) := Fin (slots p) → ZMod p
noncomputable def headVec (p : ℕ) (B : P p) : Vec p := fun j => B.coeff (p-1-j.val)

noncomputable def step {p : ℕ} (a : Option (ZMod p)) (v : Vec p) : Vec p := fun j =>
  let prev := if h : 0 < j.val then v ⟨j.val-1, by omega⟩ else 0
  match a with
  | none => prev
  | some r => v j - r*prev
noncomputable def table (p : ℕ) [Fact p.Prime] (n : ℕ) : Finset (Vec p) := by
  classical
  exact match n with
  | 0 => Finset.univ.image (fun c : ZMod p => fun j : Fin (slots p) => if j.val = 0 then c else 0)
  | k+1 => (table p k).biUnion (fun v => Finset.univ.image (fun a => step a v))

noncomputable def start (p : ℕ) (v : Vec p) : P p := ∑ j : Fin (slots p), monomial (p-1-j.val) (v j)

theorem main : ∀ (p : ℕ) [Fact p.Prime], 2^60 ≤ p →
    (∀ B : P p, B.natDegree ≤ p-1 → (Wins p B ↔ headVec p B ∉ table p (p-1))) ∧
    (∃ v : Vec p, v ∉ table p (p-1)) ∧
    (∀ v : Vec p, v ∉ table p (p-1) → (start p v).natDegree ≤ p-1 ∧ Wins p (start p v)) := by sorry
end OMA.S_mo_330862
