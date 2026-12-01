import Mathlib

/-! # On Ψ-generating paths in the Bruhat order of a Weyl group
https://mathoverflow.net/questions/370588

Counterexample formulation in type A₂, at the longest permutation of S₃.
The three positive roots are e₀-e₁, e₁-e₂, e₀-e₂ respectively.
-/
namespace OMA.S_mo_370588

inductive Root where
  | a | b | c
  deriving DecidableEq

open Root

def ends : Root → Fin 3 × Fin 3
  | a => (0,1)
  | b => (1,2)
  | c => (0,2)

abbrev W := Equiv.Perm (Fin 3)

def refl (u : Root) : W := Equiv.swap (ends u).1 (ends u).2

def inversions (w : W) : ℕ :=
  (if w 0 > w 1 then 1 else 0) + (if w 0 > w 2 then 1 else 0) +
    (if w 1 > w 2 then 1 else 0)

/-- Length-one steps by left reflections are exactly Bruhat covers. -/
def path (m : Root × Root × Root) : Prop :=
  inversions (refl m.2.2) = 1 ∧ inversions (refl m.2.1 * refl m.2.2) = 2 ∧
  refl m.1 * refl m.2.1 * refl m.2.2 = Equiv.swap 0 2

instance (m : Root × Root × Root) : Decidable (path m) := by unfold path; infer_instance

/-- Normalize the signed root eᵢ-eⱼ (only distinct indices are used). -/
def normalize (i j : Fin 3) : ℤ × Root :=
  (if i < j then 1 else -1,
   if min i j = 0 ∧ max i j = 1 then a else if min i j = 1 then b else c)

def imageRoot (u v : Root) : ℤ × Root :=
  normalize (refl u (ends v).1) (refl u (ends v).2)

abbrev Term := ℤ × (Root × Root × Root)

/-- The two positive braid generators on signed root tensors. -/
def psi₁ : Term → Term
  | (s,u,v,w) => let z := imageRoot u v; (s*z.1,z.2,u,w)

def psi₂ : Term → Term
  | (s,u,v,w) => let z := imageRoot v w; (s*z.1,u,z.2,v)

/-- Positive Matsumoto lifts of the six permutations, with a reduced word
121 for the reversal. Repeated terms retain their multiplicities. -/
def symTerms (m : Root × Root × Root) : List Term :=
  let t : Term := (1,m)
  [t,psi₁ t,psi₂ t,psi₁ (psi₂ t),psi₂ (psi₁ t),psi₁ (psi₂ (psi₁ t))]

/-- Equality of the two tensors coefficient by coefficient in the positive-root basis. -/
def generating (m : Root × Root × Root) : Prop := path m ∧ ∀ n : Root × Root × Root,
  ((symTerms m).map (fun t => if t.2 = n then t.1 else 0)).sum =
    (if path n then (1 : ℤ) else 0)

/-- For a path the product and length are already correct, so being a
reduced expression requires precisely that every label be a simple root. -/
def simpleWord (m : Root × Root × Root) : Prop := m.1 ≠ c ∧ m.2.1 ≠ c ∧ m.2.2 ≠ c

theorem main : ∃ m : Root × Root × Root, generating m ∧ ¬ simpleWord m := by sorry

end OMA.S_mo_370588
