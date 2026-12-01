import Mathlib
/-! # Counting permutations of X² that induce four quasigroup operations up to isotopy
https://mathoverflow.net/questions/454973 -/
namespace OMA.S_mo_454973
abbrev X (n : ℕ) := Fin n
abbrev P (n : ℕ) := Equiv.Perm (X n × X n)
def Latin {n : ℕ} (f : X n → X n → X n) : Prop :=
  (∀ x, Function.Bijective (f x)) ∧ (∀ y, Function.Bijective (fun x => f x y))
def good {n : ℕ} (T : P n) : Prop :=
  ∀ U ∈ [T,T.symm], Latin (fun x y => (U (x,y)).1) ∧ Latin (fun x y => (U (x,y)).2)
def flip {n : ℕ} (b : Bool) : P n := if b then Equiv.prodComm _ _ else Equiv.refl _
def iso {n : ℕ} (T S : P n) : Prop :=
  ∃ (a b c d : Equiv.Perm (X n)) (i j : Bool),
   S = ((((flip i).trans (a.prodCongr b)).trans T).trans (c.prodCongr d)).trans (flip j)
noncomputable def classes (n : ℕ) : Finset (Set (P n)) := by
 classical
 exact (Finset.univ.filter (good (n := n))).image (fun T => {S | good S ∧ iso T S})
theorem main : (classes 1).card = 1 ∧ (classes 2).card = 0 ∧ (classes 3).card = 1 := by sorry
end OMA.S_mo_454973
